import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.MarkedDescent.Sections
import Canon.Lemmas.InfinityCat.RelativeColimit
import Canon.Lemmas.InfinityCat.SectionColimit
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.LanglandsSpectral.SL.RoundTripColimit
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Sequential cocones whose legs are eventually invertible

Under a sequence, a cocone whose legs are invertible from some step on is a colimit cocone.  In a
coCartesian fibration this survives transport, so a cocone of coCartesian sections with this
property at every vertex, where the step may depend on the vertex, is a colimit cocone as well.

## Main results

* `DerivedGeometry.FurtherTheory.isColimitCocone_of_invertible_tail`.
* `DerivedGeometry.FurtherTheory.isColimitCocone_sectionsAt_of_invertible_tail`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityCat.MarkedPair

noncomputable section

namespace DerivedGeometry.FurtherTheory

/-- The natural numbers, as a shape of diagrams. -/
abbrev Steps : Type (u + 1) := ULift.{u + 1} ℕ

/-- The leg of a cocone at a vertex of its shape. -/
abbrev leg {L X : SSet.{u}} (h : L ⊗ Δ[1] ⟶ X) (l : L _⦋0⦌) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ h)

/-- The legs of a cocone under a sequence are invertible from some step on. -/
def HasInvertibleTail {X : SSet.{u + 1}} (h : nerve Steps.{u} ⊗ Δ[1] ⟶ X) : Prop :=
  ∃ n, ∀ i, n ≤ i → X.IsInvertibleEdge (leg h (nerveEquiv.symm i))

/-- **A cocone under a sequence with legs invertible from some step on is a colimit cocone.** -/
theorem isColimitCocone_of_invertible_tail {C : SSet.{u + 1}} [Quasicategory C]
    {h : nerve Steps.{u} ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hh : HasInvertibleTail h) : IsColimitCocone h x := by
  obtain ⟨n, hn⟩ := hh
  let s : Steps.{u} → Steps.{u} := fun i => ⟨i.down + n.down⟩
  have hs : Monotone s := fun i j hij => by
    change i.down + n.down ≤ j.down + n.down
    exact Nat.add_le_add_right hij _
  have gc : GaloisConnection (fun i : Steps.{u} => (⟨i.down - n.down⟩ : Steps.{u})) s :=
    fun i j => Nat.sub_le_iff_le_add
  have hcof : IsCofinal (nerveMap hs.functor) :=
    isCofinal_nerveMap_of_adjunction (GaloisConnection.adjunction gc)
  refine (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal hcof hx).1 ?_
  let h' := nerveMap hs.functor ▷ Δ[1] ≫ h
  have h₁ : ι₁ ≫ h' = SSet.const x := by rw [ι₁_comp_assoc, hx, comp_const]
  have hconst : (SSet.const x : nerve Steps.{u} ⊗ Δ[1] ⟶ C) = fst _ _ ≫ SSet.const x :=
    (comp_const _ _).symm
  refine LanglandsSpectral.isColimitCocone_of_invertible_comp (W := h') (p := ι₀ ≫ h')
    (fun i => ?_) rfl h₁
    (FoundationalLemmas.isColimitCocone_const_of_isSifted
      (isSifted_nerve_of_semilatticeSup Steps.{u}) x)
    (comp_const _ _) (comp_const _ _) rfl h₁ ?_
  · refine (isInvertibleEdge_iff_edge _).2 ?_
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective i
    have e : lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ nerveMap hs.functor ▷ Δ[1] =
        lift (SSet.const (nerveEquiv.symm (s a))) (𝟙 Δ[1]) := by
      rw [lift_whiskerRight]
      exact congrArg (fun m => lift m (𝟙 Δ[1])) ((SSet.const_comp _ _).trans
        (congrArg SSet.const (ComposableArrows.ext₀ rfl)))
    refine (congrArg C.IsInvertibleEdge (congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) e)))).mpr
        (hn (s a) (Nat.le_add_left _ _))
  · have hid : MapEdge.cls (f := SSet.const x) (g := SSet.const x)
        (SSet.const x : nerve Steps.{u} ⊗ Δ[1] ⟶ C) (comp_const _ _) (comp_const _ _) = 𝟙 _ := by
      have := MapEdge.cls_fst (SSet.const x : nerve Steps.{u} ⟶ C) (ι₀_fst_assoc _ _)
        (ι₁_fst_assoc _ _)
      simp only [← hconst] at this
      exact this
    rw [hid, Category.comp_id]

/-- In a square between two coCartesian edges, over a base square with degenerate sides, if one
side is invertible then so is the other. -/
theorem isInvertibleEdge_of_coCartesian_sides {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : InnerFibration p) (φ : Δ[1] ⊗ Δ[1] ⟶ X)
    (htop : IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ φ)))
    (hbot : IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ φ)))
    (hleft : X.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ φ)))
    (hright : ∃ s, p.app _ (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ φ)) = S.σ 0 s) :
    X.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ φ)) := by
  have := hp
  have : Quasicategory X := quasicategory_of_innerFibration p
  let v : Fin 2 → Fin 2 → X _⦋0⦌ := fun i j =>
    φ.app _ (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
  have hend : ∀ (a b : Δ[1] ⟶ (Δ[1] : SSet.{u})) (r : Fin 2) (i j : Fin 2),
      stdSimplex.δ r ≫ a = SSet.const (stdSimplex.obj₀Equiv.symm i) →
      stdSimplex.δ r ≫ b = SSet.const (stdSimplex.obj₀Equiv.symm j) →
      X.δ r (SSet.yonedaEquiv (lift a b ≫ φ)) = v i j := fun a b r i j ha hb => by
    have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ (Δ[1] : SSet.{u})) =
        SSet.const ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :
          (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) := by
      ext d y <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift_assoc, ha, hb, e]
    exact (congrArg SSet.yonedaEquiv (SSet.const_comp _ φ)).trans (SSet.yonedaEquiv_const _)
  have hδ₁ : stdSimplex.δ (1 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{u})) :=
    stdSimplex.δ_one_eq_const
  have hδ₀ : stdSimplex.δ (0 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ (Δ[1] : SSet.{u})) :=
    stdSimplex.δ_zero_eq_const
  let top : Edge (v 0 0) (v 1 0) := Edge.mk _
    (hend _ _ 1 0 0 (by rw [Category.comp_id, hδ₁]) (comp_const _ _))
    (hend _ _ 0 1 0 (by rw [Category.comp_id, hδ₀]) (comp_const _ _))
  let bot : Edge (v 0 1) (v 1 1) := Edge.mk _
    (hend _ _ 1 0 1 (by rw [Category.comp_id, hδ₁]) (comp_const _ _))
    (hend _ _ 0 1 1 (by rw [Category.comp_id, hδ₀]) (comp_const _ _))
  let left : Edge (v 0 0) (v 0 1) := Edge.mk _
    (hend _ _ 1 0 0 (comp_const _ _) (by rw [Category.comp_id, hδ₁]))
    (hend _ _ 0 0 1 (comp_const _ _) (by rw [Category.comp_id, hδ₀]))
  let right : Edge (v 1 0) (v 1 1) := Edge.mk _
    (hend _ _ 1 1 0 (comp_const _ _) (by rw [Category.comp_id, hδ₁]))
    (hend _ _ 0 1 1 (comp_const _ _) (by rw [Category.comp_id, hδ₀]))
  let diag : Edge (v 0 0) (v 1 1) := Edge.mk (SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ φ))
    (hend _ _ 1 0 0 (by rw [Category.comp_id, hδ₁]) (by rw [Category.comp_id, hδ₁]))
    (hend _ _ 0 1 1 (by rw [Category.comp_id, hδ₀]) (by rw [Category.comp_id, hδ₀]))
  obtain ⟨e₁, e₂⟩ := SSet.homMk_square φ top right left bot diag rfl rfl rfl rfl rfl
  obtain ⟨t₁⟩ := (TwoCells.nonempty_compStruct_iff top right diag).2 e₁
  obtain ⟨t₂⟩ := (TwoCells.nonempty_compStruct_iff left bot diag).2 e₂
  have hd : IsCoCartesianEdge p diag.edge := t₂.d₁ ▸ IsCoCartesianEdge.long_of_triangle hp
    t₂.simplex (t₂.d₂.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp left hleft)
    (t₂.d₀.symm ▸ hbot)
  have hr : IsCoCartesianEdge p right.edge := t₁.d₀ ▸ IsCoCartesianEdge.second_of_triangle hp
    t₁.simplex (t₁.d₂.symm ▸ htop) (t₁.d₁.symm ▸ hd)
  obtain ⟨s, hs⟩ := hright
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hp right hr ?_
  exact (congrArg S.IsInvertibleEdge hs).mpr
    ((isInvertibleEdge_iff_edge (Edge.id s)).1 (isInvertibleEdge_id s))

variable {X S K T : SSet.{u + 1}} {p : X ⟶ S}

/-- Transports of a cone with an invertible tail have one. -/
theorem hasInvertibleTail_of_isCoCartesianPath [Quasicategory S] (hp : InnerFibration p)
    (c : Δ[1] ⟶ relativeCones p (nerve Steps.{u})) (hc : relativeCones.IsCoCartesianPath c)
    (h : HasInvertibleTail
      (relativeCones.coneAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)))) :
    HasInvertibleTail (relativeCones.coneAt (c.app _ (stdSimplex.obj₀Equiv.symm 1))) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun i hi => ?_⟩
  let l : (nerve Steps.{u}) _⦋0⦌ := nerveEquiv.symm i
  let φ : Δ[1] ⊗ Δ[1] ⟶ X := lift (lift (SSet.const l) (fst _ _)) (snd _ _) ≫ relativeCones.cone c
  have hside : ∀ j : Fin 2,
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫ φ =
        lift (SSet.const l) (𝟙 _) ≫
          relativeCones.coneAt (c.app _ (stdSimplex.obj₀Equiv.symm j)) := fun j => by
    simp only [φ, relativeCones.coneAt_app, ← Category.assoc, comp_lift, lift_fst, lift_snd,
      comp_const, lift_whiskerRight, SSet.const_comp]
    rfl
  have hedge : ∀ j : Fin 2, IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ φ)) := fun j => by
    refine (congrArg (fun m => IsCoCartesianEdge p (SSet.yonedaEquiv m)) ?_).mp
      (hc.2 (l, stdSimplex.obj₀Equiv.symm j))
    ext d x
    rfl
  have hright : ∃ s, p.app _ (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ φ)) = S.σ 0 s := by
    refine ⟨(relativeCones.apex c ≫ p).app _ (stdSimplex.obj₀Equiv.symm 1), ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, relativeCones.cone_comp]
    simp only [← Category.assoc, lift_fst, lift_snd]
    simp only [Category.assoc, SSet.const_comp]
    exact InfinityCat.const_app_edge _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))
  have := isInvertibleEdge_of_coCartesian_sides hp φ (hedge 0) (hedge 1)
    ((congrArg (fun m => X.IsInvertibleEdge (SSet.yonedaEquiv m)) (hside 0)).mpr (hn i hi)) hright
  exact (congrArg (fun m => X.IsInvertibleEdge (SSet.yonedaEquiv m)) (hside 1)).mp this

/-- A cone with an invertible tail is initial over its diagram. -/
theorem isInitialOver_of_invertible_tail [Quasicategory S] (hp : IsCoCartesianFibration p)
    (z : (relativeCones p (nerve Steps.{u})) _⦋0⦌)
    (hz : HasInvertibleTail (relativeCones.coneAt z)) :
    IsInitialOver (relativeCones.toDiagrams p (nerve Steps.{u})) z := by
  refine relativeCones.isInitialOver_toDiagrams hp z fun c hc hpath s h x hh hx => ?_
  have := hp.1
  have : Quasicategory (fibre p s : SSet.{u + 1}) := quasicategory_fibre p s
  obtain ⟨n, hn⟩ := hasInvertibleTail_of_isCoCartesianPath hp.1 c hpath (hc ▸ hz)
  have h₁ : ι₁ ≫ h = SSet.const x := by
    rw [← cancel_mono (fibre p s).ι, Category.assoc, hh, relativeCones.coneAt, ι₁_comp_assoc,
      relativeCones.ι₁_cone, SSet.const_comp, lift_snd_assoc, relativeCones.apex,
      Category.id_comp, SSet.const_comp]
    exact congrArg SSet.const hx.symm
  refine isColimitCocone_of_invertible_tail h₁ ⟨n, fun i hi => ?_⟩
  have hX : X.IsInvertibleEdge ((fibre p s).ι.app _ (leg h (nerveEquiv.symm i))) := by
    have hi' := hn i hi
    rw [← hh] at hi'
    exact (congrArg X.IsInvertibleEdge
      (InfinityCat.component_comp h (fibre p s).ι (nerveEquiv.symm i))).mp hi'
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' (leg h (nerveEquiv.symm i)))
    (isCoCartesianEdge_of_isInvertibleEdge hp.1 (Edge.mk' (leg h (nerveEquiv.symm i)).1) hX)
  exact ⟨I.ofEq rfl⟩

/-- **A cocone of coCartesian sections whose legs at every vertex are invertible from some step
on is a colimit cocone.** -/
theorem isColimitCocone_sectionsAt_of_invertible_tail [Quasicategory S]
    (hp : IsCoCartesianFibration p) (g : K ⊗ T ⟶ S) (t : T _⦋0⦌)
    {h : nerve Steps.{u} ⊗ Δ[1] ⟶ (sectionsAt p g t : SSet.{u + 1})}
    {x : (sectionsAt p g t : SSet.{u + 1}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hk : ∀ k : K _⦋0⦌,
      HasInvertibleTail (lift (SSet.const k) (𝟙 _) ≫ K ◁ h ≫ sectionFamily p g t)) :
    IsColimitCocone h x := by
  obtain ⟨Ψ, hΨ⟩ := exists_hom_sections (π := p) (u := baseAt g t) (sectionFamily p g t)
    sectionFamily_comp
  let Q : Set ((sections p (baseAt g t) : SSet.{u + 1}) _⦋0⦌) :=
    {y | ∀ e : K _⦋1⦌, IsCoCartesianEdge p (((homVertexEquiv K X).symm y.1).app _ e)}
  have hfam : ∀ (e : K _⦋1⦌) (y : (sections p (baseAt g t) : SSet.{u + 1}) _⦋0⦌),
      (MonoidalClosed.uncurry (sections p (baseAt g t)).ι).app _
          (e, (sections p (baseAt g t) : SSet.{u + 1}).σ 0 y) =
        ((homVertexEquiv K X).symm y.1).app _ e := fun e y => by
    rw [show y.1 = (sections p (baseAt g t)).ι.app _ y from rfl,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply, lift_id_const_app_one]
  let j : (sectionsAt p g t : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex (sections p (baseAt g t) : SSet.{u + 1}) Q : SSet.{u + 1}) :=
    Subcomplex.lift Ψ (range_le_fullSubcomplex Ψ fun y e => by
      have hy := isCoCartesianEdge_sectionFamily (q := p) (g := g) e y
      rw [← hΨ, MonoidalClosed.uncurry_natural_left] at hy
      rw [← hfam]
      exact (congrArg (fun w => IsCoCartesianEdge p
        ((MonoidalClosed.uncurry (sections p (baseAt g t)).ι).app _ (e, w)))
        (σ_naturality_apply Ψ 0 y)).mp hy)
  obtain ⟨r, hr⟩ := exists_hom_sectionsAt (q := p) (g := g) (t := t)
    (MonoidalClosed.uncurry
      ((InfinityCat.fullSubcomplex (sections p (baseAt g t) : SSet.{u + 1}) Q).ι ≫
      (sections p (baseAt g t)).ι))
    (uncurry_sections_comp _) fun e y => by
      have hy := (vertex_mem_fullSubcomplex_iff _).1 y.2 e
      rw [← hfam] at hy
      rw [MonoidalClosed.uncurry_natural_left]
      refine (congrArg (IsCoCartesianEdge p) ?_).mp hy
      exact congrArg (fun w => (MonoidalClosed.uncurry (sections p (baseAt g t)).ι).app _ (e, w))
        (σ_naturality_apply
          (InfinityCat.fullSubcomplex (sections p (baseAt g t) : SSet.{u + 1}) Q).ι 0 y).symm
  have hj : j ≫ r = 𝟙 _ := by
    refine sectionsAt_hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hr,
      ← MonoidalClosed.uncurry_natural_left, Subcomplex.lift_ι_assoc, hΨ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hr' : r ≫ j = 𝟙 _ := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ Q).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hΨ, hr]
  have : IsIso j := ⟨r, hj, hr'⟩
  have hx' : ι₁ ≫ h ≫ Ψ = SSet.const (Ψ.app _ x) := ι₁_comp_comp_eq_const Ψ hx
  have hcol : IsColimitCocone (h ≫ Ψ) (Ψ.app _ x) := isColimitCocone_sections hx'
    fun k z hz _ => isInitialOver_of_invertible_tail hp z (by
      rw [hz, Category.assoc, MonoidalClosed.uncurry_natural_left, hΨ]
      exact hk k)
  refine (isColimitCocone_comp_iso_iff j h x).1 ?_
  refine isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_
  rw [Category.assoc, Subcomplex.lift_ι]
  exact hcol

end DerivedGeometry.FurtherTheory

end
