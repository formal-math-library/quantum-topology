import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Preimage
import Canon.Lemmas.InfinityCat.AdjunctionCorrespondence.OfFibration
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CartesianOfReflective
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.Proofs.GenerationDetects
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Right adjoints of transports and Cartesian edges

Let transport along an edge `f` of a coCartesian fibration have a right adjoint `R`.  If an edge `c`
of the fibre over the end of `f` keeps one Cartesian edge over `f` Cartesian, then `R` inverts it.
So an edge is invertible if it keeps Cartesian edges over edges whose transports generate the
fibre.

## Main results

* `InfinityCat.isInvertibleEdge_map_of_isCartesianEdge`
* `InfinityCat.isInvertibleEdge_of_isCartesianEdge_of_generated`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

section Counit

variable [Quasicategory S] (hp : IsCoCartesianFibration p) {s t : S _⦋0⦌} (f : Edge s t)
  (hC : Quasicategory (fibre p s : SSet.{u})) (hD : Quasicategory (fibre p t : SSet.{u}))
  {T : (⟨_, hC⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩} {R : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hC⟩}
  (adj : InfinityCat.Adjunction T R) {h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X}
  (hh : IsCoCartesianTransformation p f.edge h) (hh₀ : ι₀ ≫ h = (fibre p s).ι)
  (hh₁ : ι₁ ≫ h = T.hom ≫ (fibre p t).ι)
include hp hh

/-- **The counit gives Cartesian edges.** -/
theorem exists_isCartesianEdge_counit (y : (fibre p t : SSet.{u}) _⦋0⦌) :
    ∃ (α : Edge (T.hom.app _ (R.hom.app _ y)) y) (e : Edge (R.hom.app _ y).1 y.1),
      HomotopyCategory.homMk α.toTruncated =
        adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y) ∧
      p.app _ e.edge = f.edge ∧ SSet.IsCartesianEdge p e.edge ∧
      HomotopyCategory.homMk (component h hh₀ hh₁ (R.hom.app _ y)).toTruncated ≫
        HomotopyCategory.homMk (α.map (fibre p t).ι).toTruncated =
          HomotopyCategory.homMk e.toTruncated := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨α, hα⟩ := TwoCells.exists_homMk_eq
    (adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y))
  have hu : IsHomUniversal T.hom α := fun x => by
    refine Eq.mpr (congrArg Function.Bijective (funext fun φ => ?_))
      (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk x)
        (HomotopyCategory.mk y)).symm.bijective
    exact (congrArg (_ ≫ ·) hα).trans
      (adj.homotopyCategoryAdjunction.homEquiv_counit (g := φ)).symm
  have hα' : IsTerminalArrow T.hom (R.hom.app _ y) α.edge := hu.isTerminalArrow_of_hasTerminalArrows
    (hasTerminalArrows_of_isStronglyFinal adj.exists_isStronglyFinal_overObjects)
  let κ := component h hh₀ hh₁ (R.hom.app _ y)
  have hκ : κ.edge = SSet.yonedaEquiv (lift (SSet.const (R.hom.app _ y)) (𝟙 Δ[1]) ≫ h) := rfl
  let b : Edge (T.hom.app _ (R.hom.app _ y)).1 y.1 := α.map (fibre p t).ι
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_triangle_over p κ.edge b.edge
    (κ.tgt_eq.trans b.src_eq.symm)
    (SSet.yonedaEquiv (stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm f.edge))
    (by
      rw [hκ, ← SSet.yonedaEquiv_comp, Category.assoc, hh.1, ← Category.assoc, lift_snd,
        Category.id_comp, ← yonedaEquiv_δ_comp, ← Category.assoc, edge_δ_two_σ_one,
        Category.id_comp])
    (by
      have hb : b.edge = SSet.yonedaEquiv (SSet.yonedaEquiv.symm α.edge ≫ (fibre p t).ι) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [hb, ← SSet.yonedaEquiv_comp, Category.assoc, fibre_ι_comp, comp_const,
        ← yonedaEquiv_δ_comp, ← Category.assoc, edge_δ_zero_σ_one, const_comp,
        yonedaEquiv_symm_app_one, f.tgt_eq])
  let e : Edge (R.hom.app _ y).1 y.1 := Edge.mk (X.δ 1 σ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans ((congrArg _ hσ₂).trans κ.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans ((congrArg _ hσ₀).trans b.tgt_eq))
  refine ⟨α, e, hα, ?_, ?_, (TwoCells.nonempty_compStruct_iff κ b e).1
    ⟨Edge.CompStruct.mk σ hσ₂ hσ₀ rfl⟩⟩
  · change p.app _ (X.δ 1 σ) = _
    rw [δ_naturality_apply, hσp, ← yonedaEquiv_δ_comp, ← Category.assoc, edge_δ_one_σ_one,
      Category.id_comp, Equiv.apply_symm_apply]
  · have e' : X.δ 1 σ = SSet.yonedaEquiv (stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm σ) := by
      rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    change SSet.IsCartesianEdge p (X.δ 1 σ)
    rw [e']
    exact CartesianLifts.isCartesianEdge_of_isTerminalArrow hp f h hh hh₀ hh₁ _ α.edge hα' _
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, hσ₂, hκ, Equiv.symm_apply_apply])
      (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, hσ₀]
        exact SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl))
      (by rw [yonedaEquiv_symm_app p, hσp, Equiv.symm_apply_apply])

include adj hh₀ hh₁ in
/-- **The right adjoint inverts an edge** that keeps a Cartesian edge Cartesian. -/
theorem isInvertibleEdge_map_of_isCartesianEdge {y y' : (fibre p t : SSet.{u}) _⦋0⦌}
    (c : Edge y y') (τ : X _⦋2⦌) (h₀ : X.δ 0 τ = c.edge.1) (hf : p.app _ (X.δ 2 τ) = f.edge)
    (h₂ : SSet.IsCartesianEdge p (X.δ 2 τ)) (h₁ : SSet.IsCartesianEdge p (X.δ 1 τ)) :
    IsInvertibleEdge (c.map R.hom) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨α, e, hα, hep, hec, hE⟩ := exists_isCartesianEdge_counit hp f hC hD adj hh hh₀ hh₁ y
  obtain ⟨α', e', hα', -, hec', hE'⟩ := exists_isCartesianEdge_counit hp f hC hD adj hh hh₀ hh₁ y'
  let c' : Edge y.1 y'.1 := c.map (fibre p t).ι
  let r : Edge (R.hom.app _ y).1 (R.hom.app _ y').1 := (c.map R.hom).map (fibre p s).ι
  have hτ : X.δ 0 (X.δ 2 τ) = y.1 := ((X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) τ).trans
    (congrArg _ h₀)).trans c'.src_eq
  let k : Edge (X.δ 1 (X.δ 2 τ)) y.1 := Edge.mk (X.δ 2 τ) rfl hτ
  let m : Edge (X.δ 1 (X.δ 2 τ)) y'.1 := Edge.mk (X.δ 1 τ)
    (X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl τ).symm
    ((X.δ_comp_δ_self_apply (i := 0) τ).symm.trans ((congrArg _ h₀).trans c'.tgt_eq))
  have hm := (TwoCells.nonempty_compStruct_iff k c' m).1 ⟨Edge.CompStruct.mk τ rfl h₀ rfl⟩
  -- the comparison of the two Cartesian edges
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := InfinityCat.IsCartesianEdge.exists_two_simplex hec k.edge
    (hτ.trans e.tgt_eq.symm) (S.σ 0 f.edge)
    ((S.δ_comp_σ_self_apply 0 _).trans hep.symm) ((S.δ_comp_σ_succ_apply 0 _).trans hf.symm)
  let θ : Edge (X.δ 1 (X.δ 2 τ)) (R.hom.app _ y).1 := Edge.mk (X.δ 2 σ)
    ((X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl σ).trans (congrArg _ hσ₁))
    ((X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).trans ((congrArg _ hσ₀).trans e.src_eq))
  have hθ := (TwoCells.nonempty_compStruct_iff θ e k).1 ⟨Edge.CompStruct.mk σ rfl hσ₀ hσ₁⟩
  have hθi : IsInvertibleEdge θ := InfinityCat.IsCartesianEdge.isInvertibleEdge_of_degenerate hp.1 θ
    (InfinityCat.IsCartesianEdge.first_of_triangle hp.1 σ (hσ₀.symm ▸ hec) (hσ₁.symm ▸ h₂))
    (s := s) (by
      change p.app _ (X.δ 2 σ) = _
      rw [δ_naturality_apply, hσ]
      exact (S.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans
        (congrArg _ f.src_eq))
  -- naturality
  have hn : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated =
      HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated := by
    have h₃ := adj.homotopyCategoryAdjunction.counit.naturality
      (HomotopyCategory.homMk c.toTruncated)
    rw [← hα, ← hα'] at h₃
    let Φ := Truncated.mapHomotopyCategory ((truncation 2).map (fibre p t).ι)
    have h₄ := (Φ.map_comp _ _).symm.trans ((congrArg Φ.map h₃).trans (Φ.map_comp _ _))
    rw [← hE, ← hE']
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (homMk_component_square h hh₀ hh₁ (c.map R.hom))).trans (Category.assoc _ _ _))
  obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk θ.toTruncated ≫
    HomotopyCategory.homMk r.toTruncated)
  obtain ⟨v⟩ := (TwoCells.nonempty_compStruct_iff u e' m).2 (by
    rw [hu, Category.assoc, ← hn, ← Category.assoc, hθ, hm])
  have huc : SSet.IsCartesianEdge p u.edge := v.d₂ ▸
    InfinityCat.IsCartesianEdge.first_of_triangle hp.1 v.simplex (v.d₀.symm ▸ hec') (v.d₁.symm ▸ h₁)
  obtain ⟨I⟩ := hθi.nonempty_invStruct
  have hI := ((TwoCells.nonempty_compStruct_iff I.inv θ (Edge.id _)).1 ⟨I.invHomId⟩).trans
    (HomotopyCategory.homMk_id _)
  obtain ⟨l⟩ := (TwoCells.nonempty_compStruct_iff I.inv u r).2 (by
    rw [hu, ← Category.assoc, hI, Category.id_comp])
  have hr : SSet.IsCartesianEdge p r.edge := l.d₁ ▸
    InfinityCat.IsCartesianEdge.long_of_triangle hp.1 l.simplex (l.d₀.symm ▸ huc) (l.d₂.symm ▸
      isCartesianEdge_of_isInvertibleEdge hp.1 I.inv ⟨θ, θ, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩)
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (c.map R.hom).edge) rfl
    (isInvertibleEdge_fibre_of_isCartesianEdge hp (c.map R.hom).edge hr)

end Counit

/-- Closure under colimit cocones, for cones as points of their space. -/
theorem isClosedUnderSmallColimits_of_isColimitCocone {C : SSet.{u}} [Quasicategory C]
    {P : Set (C _⦋0⦌)}
    (hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      IsColimitCocone h x → (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ P) → x ∈ P) :
    IsClosedUnderSmallColimits.{w} C P := fun K hK p c hp hc =>
  hP K hK (coconeCylinder c) _ (isColimitCocone_of_sset hc) fun k => by
    rw [ι₀_coconeCylinder]
    exact hp k

/-- **Edges that keep Cartesian edges are invertible**, if the sources of these generate. -/
theorem isInvertibleEdge_of_isCartesianEdge_of_generated [Quasicategory S]
    (hp : IsCoCartesianFibration p) {t : S _⦋0⦌} {I : Type*} {s : I → S _⦋0⦌}
    (f : ∀ i, Edge (s i) t) (hC : ∀ i, Quasicategory (fibre p (s i) : SSet.{u}))
    (hD : Quasicategory (fibre p t : SSet.{u}))
    {T : ∀ i, (⟨_, hC i⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩}
    {R : ∀ i, (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hC i⟩}
    (adj : ∀ i, InfinityCat.Adjunction (T i) (R i))
    (hT : ∀ i, IsAssociatedFunctor p (f i) (T i).hom)
    (hgen : ∀ x, x ∈ Generation.smallColimitClosure.{w} (fibre p t : SSet.{u})
      {x | ∃ i y, (T i).hom.app _ y = x})
    {y y' : (fibre p t : SSet.{u}) _⦋0⦌} (c : Edge y y')
    (h : ∀ i, ∃ τ : X _⦋2⦌, X.δ 0 τ = c.edge.1 ∧ p.app _ (X.δ 2 τ) = (f i).edge ∧
      SSet.IsCartesianEdge p (X.δ 2 τ) ∧ SSet.IsCartesianEdge p (X.δ 1 τ)) :
    IsInvertibleEdge c := by
  refine Adjunction.isInvertibleEdge_of_map_of_generated_family (C := fun i => ⟨_, hC i⟩)
    (D := ⟨_, hD⟩) adj {K | ∀ n, Small.{w} (K.obj n)} (fun P hT' hP x => ?_) c fun i => ?_
  · have hP' := isClosedUnderSmallColimits_of_isColimitCocone fun K hK => hP K hK
    exact hgen x P (fun _ ⟨i, z, hz⟩ => hz ▸ hT' i z)
      (fun e he ha => hP'.mem_of_isInvertibleEdge ha e he) hP'
  · obtain ⟨τ, h₀, hf, h₂, h₁⟩ := h i
    obtain ⟨_, hh, hh₀, hh₁⟩ := hT i
    exact isInvertibleEdge_map_of_isCartesianEdge hp (f i) (hC i) hD (adj i) hh hh₀ hh₁ c τ h₀ hf h₂
      h₁

end InfinityCat

end
