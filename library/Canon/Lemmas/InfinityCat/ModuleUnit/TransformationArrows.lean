import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.LeftModuleObject
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# CoCartesian edges over the components of a natural transformation

For a coCartesian fibration `p : X ⟶ N(D)` and a natural transformation `α : F ⟶ G` of functors
`C ⥤ D`, the coCartesian edges of `X` over the components of `α` form a simplicial set over
`N(C)`.  Taking the source is a trivial fibration to the base change of `p` along `F`, so they
form a coCartesian fibration, whose coCartesian edges are those with coCartesian source.

## Main definitions and results

* `InfinityCat.transformationArrow`, `InfinityCat.TransformationArrows`.
* `InfinityCat.TransformationArrows.mk`: maps into it from homotopies with coCartesian components.
* `InfinityCat.TransformationArrows.rlp_start`: the source is a trivial fibration.
* `InfinityCat.TransformationArrows.rlp_fibreStart`: the source on the fibres.
* `InfinityCat.TransformationArrows.isCoCartesianFibration_toBase`,
  `InfinityCat.TransformationArrows.isCoCartesianEdge_toBase_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}

/-- A natural transformation sends an object to its component, as an edge. -/
noncomputable def transformationArrow (α : F ⟶ G) :
    nerve C ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D) :=
  curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy α)

/-- The source of the component. -/
theorem transformationArrow_arrowEnd_zero (α : F ⟶ G) :
    transformationArrow α ≫ arrowEnd (nerve D) 0 = nerveMap F := by
  rw [transformationArrow, curry_arrowEnd, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  exact ι₀_nerveHomotopy α

/-- The target of the component. -/
theorem transformationArrow_arrowEnd_one (α : F ⟶ G) :
    transformationArrow α ≫ arrowEnd (nerve D) 1 = nerveMap G := by
  rw [transformationArrow, curry_arrowEnd, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  exact ι₁_nerveHomotopy α

variable {X : SSet.{u}} (p : X ⟶ nerve D) (α : F ⟶ G)

/-- The coCartesian edges of `X` over the components of `α`. -/
noncomputable abbrev TransformationArrows : SSet.{u} :=
  pullback ((coCartesianArrows p).ι ≫ (ihom (Δ[1] : SSet.{u})).map p) (transformationArrow α)

namespace TransformationArrows

/-- The edge. -/
noncomputable def arrow : TransformationArrows p α ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  pullback.fst _ _ ≫ (coCartesianArrows p).ι

/-- The object of `C`. -/
noncomputable def toBase : TransformationArrows p α ⟶ nerve C :=
  pullback.snd _ _

/-- The edge as a homotopy. -/
noncomputable def homotopy : TransformationArrows p α ⊗ Δ[1] ⟶ X :=
  lift (snd _ _) (fst _ _) ≫ uncurry (arrow p α)

/-- The edge lies over the component. -/
theorem arrow_comp :
    arrow p α ≫ (ihom (Δ[1] : SSet.{u})).map p = toBase p α ≫ transformationArrow α := by
  rw [arrow, toBase, Category.assoc, pullback.condition]

/-- The homotopy lies over the transformation. -/
theorem homotopy_comp :
    homotopy p α ≫ p = toBase p α ▷ Δ[1] ≫ nerveHomotopy α := by
  rw [homotopy, Category.assoc, ← uncurry_natural_right, arrow_comp, uncurry_natural_left,
    transformationArrow, uncurry_curry, lift_whiskerLeft_assoc, ← Category.assoc, comp_lift,
    lift_snd, lift_fst]
  exact congrArg (· ≫ nerveHomotopy α)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The source of the edge, with the object of `C`. -/
noncomputable def start : TransformationArrows p α ⟶ pullback p (nerveMap F) :=
  pullback.lift (arrow p α ≫ arrowEnd X 0) (toBase p α) (by
    rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, arrow_comp, Category.assoc,
      transformationArrow_arrowEnd_zero])

/-- The source of the edge is the start of the homotopy. -/
theorem ι₀_homotopy : ι₀ ≫ homotopy p α = arrow p α ≫ arrowEnd X 0 := by
  rw [homotopy, ← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
  exact lift_const_uncurry (arrow p α) 0

/-- The target of the edge is the end of the homotopy. -/
theorem ι₁_homotopy : ι₁ ≫ homotopy p α = arrow p α ≫ arrowEnd X 1 := by
  rw [homotopy, ← Category.assoc, comp_lift, ι₁_snd, ι₁_fst]
  exact lift_const_uncurry (arrow p α) 1

/-- The edges of the homotopy are coCartesian. -/
theorem isCoCartesianEdge_homotopy (x : (TransformationArrows p α) _⦋0⦌) :
    IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ homotopy p α)) := by
  have h : IsCoCartesianEdge p (ihomEdge ((arrow p α).app _ x)) :=
    (vertex_mem_fullSubcomplex_iff _).1
      ((pullback.fst ((coCartesianArrows p).ι ≫ (ihom (Δ[1] : SSet.{u})).map p)
        (transformationArrow α)).app _ x).2
  rw [ihomEdge_app] at h
  rwa [homotopy, ← Category.assoc, comp_lift, lift_snd, lift_fst]

variable {p α}

section

variable {K : SSet.{u}}

/-- The map into the edges over the components given by a homotopy with coCartesian components
over the transformation. -/
noncomputable def mk (h : K ⊗ Δ[1] ⟶ X) (g : K ⟶ nerve C)
    (hh : h ≫ p = g ▷ Δ[1] ≫ nerveHomotopy α)
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) :
    K ⟶ TransformationArrows p α :=
  pullback.lift
    (Subcomplex.lift (curry (lift (snd _ _) (fst _ _) ≫ h)) (range_le_fullSubcomplex _ fun k => by
      change IsCoCartesianEdge p (ihomEdge _)
      rw [ihomEdge_app, uncurry_curry, ← Category.assoc, comp_lift, lift_snd, lift_fst]
      exact hc k))
    g (by
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map p)
        (Subcomplex.lift_ι _ _))).trans ?_
      change curry _ ≫ _ = g ≫ curry _
      rw [← curry_natural_right, ← curry_natural_left, Category.assoc, hh]
      refine congrArg curry ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _)))
      exact congrArg (· ≫ nerveHomotopy α)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))

/-- Its object of `C`. -/
theorem mk_toBase (h : K ⊗ Δ[1] ⟶ X) (g : K ⟶ nerve C)
    (hh : h ≫ p = g ▷ Δ[1] ≫ nerveHomotopy α)
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) : mk h g hh hc ≫ toBase p α = g :=
  pullback.lift_snd _ _ _

/-- Its edge. -/
theorem mk_arrow (h : K ⊗ Δ[1] ⟶ X) (g : K ⟶ nerve C)
    (hh : h ≫ p = g ▷ Δ[1] ≫ nerveHomotopy α)
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) :
    mk h g hh hc ≫ arrow p α = curry (lift (snd _ _) (fst _ _) ≫ h) := by
  rw [mk, arrow, pullback.lift_fst_assoc]
  exact Subcomplex.lift_ι _ _

/-- Its homotopy. -/
theorem mk_homotopy (h : K ⊗ Δ[1] ⟶ X) (g : K ⟶ nerve C)
    (hh : h ≫ p = g ▷ Δ[1] ≫ nerveHomotopy α)
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) : mk h g hh hc ▷ Δ[1] ≫ homotopy p α = h := by
  have e : mk h g hh hc ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) =
      lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ mk h g hh hc :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [homotopy, reassoc_of% e, ← uncurry_natural_left, mk_arrow, uncurry_curry, ← Category.assoc,
    comp_lift, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]

end

/-- Maps into the edges over the components are determined by the homotopy and the object. -/
theorem hom_ext {K : SSet.{u}} {σ τ : K ⟶ TransformationArrows p α}
    (h₁ : σ ▷ Δ[1] ≫ homotopy p α = τ ▷ Δ[1] ≫ homotopy p α)
    (h₂ : σ ≫ toBase p α = τ ≫ toBase p α) : σ = τ := by
  have key : ∀ ρ : K ⟶ TransformationArrows p α, uncurry (ρ ≫ arrow p α) =
      lift (snd _ _) (fst _ _) ≫ ρ ▷ Δ[1] ≫ homotopy p α := fun ρ => by
    have e : ρ ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) = lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ ρ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [uncurry_natural_left, homotopy, reassoc_of% e, ← Category.assoc, comp_lift, lift_snd,
      lift_fst, lift_fst_snd, Category.id_comp]
  refine pullback.hom_ext ((cancel_mono (coCartesianArrows p).ι).1 ?_) h₂
  refine uncurry_injective ?_
  rw [Category.assoc, Category.assoc, ← arrow, key, key, h₁]

/-- Maps into the edges over the components extend along monomorphisms when their sources do. -/
theorem exists_extension (hp : IsCoCartesianFibration p) {A K : SSet.{u}} (i : A ⟶ K) [Mono i]
    (σ : A ⟶ TransformationArrows p α) (g : K ⟶ nerve C) (a : K ⟶ X)
    (hσ : σ ≫ toBase p α = i ≫ g) (ha : a ≫ p = g ≫ nerveMap F)
    (hia : i ≫ a = σ ≫ arrow p α ≫ arrowEnd X 0) :
    ∃ σ' : K ⟶ TransformationArrows p α, i ≫ σ' = σ ∧ σ' ≫ toBase p α = g ∧
      σ' ≫ arrow p α ≫ arrowEnd X 0 = a := by
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := hp.exists_coCartesian_homotopy_of_mono i a
    (g ▷ Δ[1] ≫ nerveHomotopy α) (σ ▷ Δ[1] ≫ homotopy p α)
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, ha])
    (by rw [Category.assoc, homotopy_comp, ← comp_whiskerRight_assoc, hσ,
      comp_whiskerRight_assoc])
    (by rw [ι₀_comp_assoc, ι₀_homotopy, hia])
    (fun k => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact isCoCartesianEdge_homotopy p α _)
  refine ⟨mk l g hl₁ hl₄, hom_ext ?_ ?_, mk_toBase _ _ _ _, ?_⟩
  · rw [comp_whiskerRight_assoc, mk_homotopy, hl₂]
  · rw [Category.assoc, mk_toBase, hσ]
  · rw [← ι₀_homotopy, ← ι₀_comp_assoc, mk_homotopy, hl₃]

/-- The source is a trivial fibration. -/
theorem rlp_start (hp : IsCoCartesianFibration p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (start p α) := by
  intro A K i hi
  have : Mono i := hi
  refine ⟨fun {σ b} sq => ?_⟩
  have h₁ := congrArg (· ≫ pullback.fst p (nerveMap F)) sq.w
  have h₂ := congrArg (· ≫ pullback.snd p (nerveMap F)) sq.w
  simp only [start, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  obtain ⟨σ', hσ₁, hσ₂, hσ₃⟩ := exists_extension hp i σ (b ≫ pullback.snd _ _)
    (b ≫ pullback.fst _ _) h₂ (by simp only [Category.assoc, pullback.condition]) h₁.symm
  exact ⟨⟨⟨σ', hσ₁, pullback.hom_ext
    (by rw [Category.assoc, start, pullback.lift_fst, hσ₃])
    (by rw [Category.assoc, start, pullback.lift_snd, hσ₂])⟩⟩⟩

/-- The edges over the components form a coCartesian fibration over `N(C)`. -/
theorem isCoCartesianFibration_toBase (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (toBase p α) := by
  have hb := IsCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback p (nerveMap F)) hp
  have hr := rlp_start (α := α) hp
  have e : start p α ≫ pullback.snd p (nerveMap F) = toBase p α := pullback.lift_snd _ _ _
  refine ⟨⟨fun {A B} i hi => ?_⟩, fun x f hf => ?_⟩
  · refine ⟨fun {a b} sq => ?_⟩
    have := hb.1
    have := mem_innerFibrations (pullback.snd p (nerveMap F)) i hi
    have sq' : CommSq (a ≫ start p α) i (pullback.snd p (nerveMap F)) b :=
      ⟨by rw [Category.assoc, e, sq.w]⟩
    have : Mono i := by
      obtain ⟨h0, hn⟩ := hi
      infer_instance
    obtain ⟨l, hl₁, hl₂⟩ := exists_lift_of_rlp_mono hr _ a sq'.lift sq'.fac_left.symm
    exact ⟨⟨⟨l, hl₁, by rw [← e, reassoc_of% hl₂, sq'.fac_right]⟩⟩⟩
  · obtain ⟨y, hy₁, hy₂, hy⟩ := hb.2 ((start p α).app _ x) f
      (hf.trans (congrArg (fun φ => φ.app _ x) e).symm)
    obtain ⟨l, hl₁, hl₂⟩ := exists_lift_of_rlp_mono hr (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, hy₁, SSet.yonedaEquiv_symm_comp])
    have hl : (start p α).app _ (SSet.yonedaEquiv l) = y := by
      rw [← SSet.yonedaEquiv_comp, hl₂, Equiv.apply_symm_apply]
    refine ⟨SSet.yonedaEquiv l, ?_, ?_, ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hl₁, Equiv.apply_symm_apply]
    · rw [← e]
      exact (congrArg (fun z => (pullback.snd p (nerveMap F)).app _ z) hl).trans hy₂
    · rw [← e, isCoCartesianEdge_comp_iff_of_rlp hr, hl]
      exact hy

/-- An edge is coCartesian over `N(C)` exactly when its source is coCartesian. -/
theorem isCoCartesianEdge_toBase_iff (hp : IsCoCartesianFibration p)
    (e : (TransformationArrows p α) _⦋1⦌) :
    IsCoCartesianEdge (toBase p α) e ↔
      IsCoCartesianEdge p ((arrow p α ≫ arrowEnd X 0).app _ e) := by
  rw [show toBase p α = start p α ≫ pullback.snd p (nerveMap F) from
      (pullback.lift_snd _ _ _).symm,
    isCoCartesianEdge_comp_iff_of_rlp (rlp_start hp),
    ← Straightening.isCoCartesianEdge_app_iff_of_isPullback hp (IsPullback.of_hasPullback p (nerveMap F))]
  exact iff_of_eq (congrArg (IsCoCartesianEdge p)
    (congrArg (fun φ : TransformationArrows p α ⟶ X => φ.app _ e) (pullback.lift_fst _ _ _)))

/-- The source of an edge over the component at `c`, in the fibre over the source of the
component. -/
noncomputable def fibreStart (c : (nerve C) _⦋0⦌) (d : (nerve D) _⦋0⦌)
    (hd : (nerveMap F).app _ c = d) :
    (fibre (toBase p α) c : SSet.{u}) ⟶ fibre p d :=
  Subcomplex.lift ((fibre (toBase p α) c).ι ≫ arrow p α ≫ arrowEnd X 0)
    (range_le_fibre p d _ (by
      have e : (arrow p α ≫ arrowEnd X 0) ≫ p = toBase p α ≫ nerveMap F := by
        rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, arrow_comp, Category.assoc,
          transformationArrow_arrowEnd_zero]
      rw [Category.assoc, e, ← Category.assoc, fibre_ι_comp, const_comp, hd]))

/-- The source of an edge over a component, in the total space. -/
@[reassoc (attr := simp)]
theorem fibreStart_ι (c : (nerve C) _⦋0⦌) (d : (nerve D) _⦋0⦌)
    (hd : (nerveMap F).app _ c = d) :
    fibreStart c d hd ≫ (fibre p d).ι =
      (fibre (toBase p α) c).ι ≫ arrow p α ≫ arrowEnd X 0 :=
  Subcomplex.lift_ι _ _

/-- The source is a trivial fibration of fibres. -/
theorem rlp_fibreStart (hp : IsCoCartesianFibration p) (c : (nerve C) _⦋0⦌)
    (d : (nerve D) _⦋0⦌) (hd : (nerveMap F).app _ c = d) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fibreStart (p := p) (α := α) c d hd) := by
  intro A K i hi
  have : Mono i := hi
  refine ⟨fun {σ b} sq => ?_⟩
  have hw : σ ≫ (fibre (toBase p α) c).ι ≫ arrow p α ≫ arrowEnd X 0 =
      i ≫ b ≫ (fibre p d).ι := by
    rw [← fibreStart_ι c d hd, sq.w_assoc]
  obtain ⟨σ', h₁, h₂, h₃⟩ := exists_extension hp i (σ ≫ (fibre (toBase p α) c).ι) (SSet.const c)
    (b ≫ (fibre p d).ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
    (by rw [Category.assoc, fibre_ι_comp, comp_const, const_comp, hd])
    (by rw [Category.assoc, hw])
  refine ⟨⟨⟨Subcomplex.lift σ' (range_le_fibre (toBase p α) c _ h₂), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre (toBase p α) c).ι, Category.assoc, Subcomplex.lift_ι, h₁]
  · rw [← cancel_mono (fibre p d).ι, Category.assoc, fibreStart_ι, ← Category.assoc,
      Subcomplex.lift_ι, h₃]

end TransformationArrows

end InfinityCat
