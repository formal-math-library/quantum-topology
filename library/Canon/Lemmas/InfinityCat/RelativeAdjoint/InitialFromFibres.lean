import Canon.Lemmas.InfinityCat.CommaInitialOverSource
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.RelativeAdjoint.CoCartesian
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialVertices
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Relative left adjoints from universal arrows in the fibres

Let `r : N ⟶ B` and `ρ : B ⟶ S` be maps and `U : M ⟶ N` a map of coCartesian fibrations over `S`
that preserves coCartesian edges.  An arrow of a fibre that is universal to the map of fibres is
initial among the vertical arrows of the fibre out of their sources.  So if every object has such
an arrow, vertical over `B`, whose transports along coCartesian edges are again universal, these
arrows extend to a section of the vertical arrows over `B` with initial values: a left adjoint of
`U` relative to `B` (Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `InfinityCat.vertArrows.isFibrewiseInitialOver_of_isUniversalArrow`: fibrewise initiality.
* `InfinityCat.vertArrows.exists_section_of_universal`: the section.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.vertArrows

variable {M N B S : SSet.{u}}

/-- An arrow of a fibre that is universal to the map of fibres is initial, within the fibre, among
the vertical arrows out of their sources. -/
theorem isFibrewiseInitialOver_of_isUniversalArrow {q : N ⟶ S} {U : M ⟶ N} {s : S _⦋0⦌}
    [Quasicategory (fibre q s : SSet.{u})] [Quasicategory (fibre (U ≫ q) s : SSet.{u})]
    (z : (vertArrows q (𝟙 N) U) _⦋0⦌) {x : (fibre (U ≫ q) s : SSet.{u}) _⦋0⦌}
    {n : (fibre q s : SSet.{u}) _⦋0⦌} (e : Edge n ((fibreMap U rfl s).app _ x))
    (hx : (π₁ q (𝟙 N) U).app _ z = x.1) (hn : (π₀ q (𝟙 N) U).app _ z = n.1)
    (he : cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) = e.edge.1)
    (hu : IsUniversalArrow (fibreMap U rfl s) e) :
    IsFibrewiseInitialOver (π₀ q (𝟙 N) U) q z := by
  intro k σ τ hστ hσz hτq
  have hs : q.app _ ((π₀ q (𝟙 N) U).app _ z) = s := by
    rw [hn]
    exact (vertex_mem_fibre_iff _ _ _).1 n.2
  rw [hs] at hτq
  have hσq₀ : σ ≫ π₀ q (𝟙 N) U ≫ q = SSet.const s := by
    rw [reassoc_of% hστ, hτq, comp_const]
  have hσq : σ ≫ π₁ q (𝟙 N) U ≫ U ≫ q = SSet.const s := by
    rw [π₁_comp_proj, Category.id_comp, hσq₀]
  let G := fibreMap (q := q) (p := U ≫ q) U rfl s
  let g : (∂Δ[k + 1] : SSet.{u}) ⟶ fibre (U ≫ q) s := Subcomplex.lift (σ ≫ π₁ q (𝟙 N) U)
    (range_le_fibre _ _ _ (by rw [Category.assoc, hσq]))
  let a : Δ[1] ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ fibre q s := Subcomplex.lift (arrow σ)
    (range_le_fibre _ _ _ (by
      rw [arrow_comp_proj, Category.id_comp, hσq₀, comp_const]))
  let τ' : (Δ[k + 1] : SSet.{u}) ⟶ fibre q s := Subcomplex.lift τ (range_le_fibre _ _ _ hτq)
  have hg : g ≫ (fibre (U ≫ q) s).ι = σ ≫ π₁ q (𝟙 N) U := Subcomplex.lift_ι _ _
  have ha : a ≫ (fibre q s).ι = arrow σ := Subcomplex.lift_ι _ _
  have hG : G ≫ (fibre q s).ι = (fibre (U ≫ q) s).ι ≫ U := Subcomplex.lift_ι _ _
  have hend : ∀ (T : SSet.{u}) (H : Δ[1] ⊗ T ⟶ (fibre q s : SSet.{u})) (i : Fin 2),
      MonoidalClosed.curry H ≫ SSet.evalAt _ (stdSimplex.obj₀Equiv.symm i) = endIncl i T ≫ H :=
    fun T H i => SSet.curry_comp_evalAt H _
  let σ' : (∂Δ[k + 1] : SSet.{u}) ⟶ pullback G (arrowTarget _) :=
    pullback.lift g (MonoidalClosed.curry a) ((cancel_mono (fibre q s).ι).1 (by
      rw [arrowTarget_eq, hend, Category.assoc, hG, Category.assoc, ha, endIncl_one_arrow, reassoc_of% hg]))
  have hu' := underObjects.isStronglyInitial_of_isUniversalArrow hu
  obtain ⟨l, hl, hlτ⟩ := isInitialOver_source_of_isStronglyInitial G hu' k σ' τ'
    ((cancel_mono (fibre q s).ι).1 (by
      rw [pullback.lift_snd_assoc, arrowSource_eq, hend, Category.assoc, ha, endIncl_zero_arrow,
        Category.comp_id, hστ, Category.assoc, Subcomplex.lift_ι]))
    (by
      refine SSet.yonedaEquiv.symm.injective ?_
      simp only [SSet.yonedaEquiv_symm_zero]
      rw [← SSet.const_comp, ← SSet.const_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.assoc,
          show underToArrowsInto G n ≫ pullback.fst _ _ = underObjects.base G n from
            pullback.lift_fst _ _ _]
        refine (cancel_mono (fibre (U ≫ q) s).ι).1 ?_
        rw [Category.assoc, hg, const_comp, const_comp, NatTrans.comp_app_apply, hσz, hx,
          underObjects.base_ofEdge, const_comp]
        rfl
      · rw [Category.assoc, pullback.lift_snd, Category.assoc,
          show underToArrowsInto G n ≫ pullback.snd _ _ = pullback.fst _ _ from
            pullback.lift_snd _ _ _]
        refine MonoidalClosed.uncurry_injective ((cancel_mono (fibre q s).ι).1 ?_)
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc, ha,
          ← arrow_comp, const_comp, hσz]
        have hh := congrArg (fun φ => lift (snd _ _) (fst _ _) ≫ φ ≫ (fibre q s).ι)
          (underObjects.homotopy_const_ofEdge e Δ[0])
        simp only [underObjects.homotopy, ← Category.assoc, comp_lift, lift_fst, lift_snd,
          lift_fst_snd, Category.id_comp] at hh
        rw [hh, Category.assoc, SSet.yonedaEquiv_symm_comp]
        have hp : fst (Δ[1] : SSet.{u}) Δ[0] ≫
            lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        refine Eq.trans ?_ (congrArg (fun e' => fst (Δ[1] : SSet.{u}) Δ[0] ≫
          SSet.yonedaEquiv.symm e') he)
        rw [cylinderEdge, Equiv.symm_apply_apply, reassoc_of% hp])
  obtain ⟨l', hl₀, hl₁, hla⟩ := exists_lift (q := q) (f₀ := 𝟙 N) (f₁ := U) τ
    (l ≫ pullback.fst _ _ ≫ (fibre (U ≫ q) s).ι)
    (MonoidalClosed.uncurry (l ≫ pullback.snd _ _) ≫ (fibre q s).ι)
    (by
      rw [← reassoc_of% (hend _ _ 0), MonoidalClosed.curry_uncurry, Category.comp_id]
      exact (congrArg (· ≫ (fibre q s).ι) ((Category.assoc _ _ _).trans hlτ)).trans
        (Subcomplex.lift_ι _ _))
    (by
      rw [← reassoc_of% (hend _ _ 1), MonoidalClosed.curry_uncurry]
      simp only [Category.assoc]
      exact congrArg (l ≫ ·) ((pullback.condition_assoc _).symm.trans
        (by rw [hG]))) (by simp only [Category.assoc, Category.id_comp, fibre_ι_comp,
      comp_const, hτq])
  refine ⟨l', hom_ext ?_ ?_ ?_, hl₀⟩
  · rw [Category.assoc, hl₀, hστ]
  · rw [Category.assoc, hl₁, reassoc_of% hl, pullback.lift_fst_assoc, hg]
  · rw [arrow_comp, hla, ← MonoidalClosed.uncurry_natural_left_assoc, reassoc_of% hl,
      pullback.lift_snd, MonoidalClosed.uncurry_curry, ha]

/-- **Relative left adjoints from universal arrows in the fibres.**  If every object has an arrow
of its fibre, over a degenerate edge of `B`, that is universal to the map of fibres and stays so
under transport along coCartesian edges, the vertical arrows over `B` have a section over their
sources with initial values, which these arrows are. -/
theorem exists_section_of_universal [Quasicategory B] [Quasicategory S] {r : N ⟶ B}
    {ρ : B ⟶ S} {U : M ⟶ N} {p : M ⟶ S} [InnerFibration r] [InnerFibration (U ≫ r)]
    (hp' : U ≫ r ≫ ρ = p) (hq : IsCoCartesianFibration (r ≫ ρ)) (hp : IsCoCartesianFibration p)
    (hU : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge (r ≫ ρ) (U.app _ e))
    (hfree : ∀ (s : S _⦋0⦌) (n : (fibre (r ≫ ρ) s : SSet.{u}) _⦋0⦌),
      ∃ (x : (fibre p s : SSet.{u}) _⦋0⦌) (a : Edge n ((fibreMap U hp' s).app _ x)),
        r.app _ a.edge.1 = B.σ 0 (r.app _ n.1) ∧ IsUniversalArrow (fibreMap U hp' s) a ∧
        ∀ (s' : S _⦋0⦌) (n' : (fibre (r ≫ ρ) s' : SSet.{u}) _⦋0⦌)
          (x' : (fibre p s' : SSet.{u}) _⦋0⦌) (a' : Edge n' ((fibreMap U hp' s').app _ x'))
          (e : Edge n.1 n'.1) (f : Edge x.1 x'.1),
          haveI : InnerFibration (r ≫ ρ) := hq.1
          haveI : Quasicategory N := quasicategory_of_innerFibration (r ≫ ρ)
          IsCoCartesianEdge (r ≫ ρ) e.edge → IsCoCartesianEdge p f.edge →
          HomotopyCategory.homMk e.toTruncated ≫
              HomotopyCategory.homMk (a'.map (fibre (r ≫ ρ) s').ι).toTruncated =
            HomotopyCategory.homMk (a.map (fibre (r ≫ ρ) s).ι).toTruncated ≫
              HomotopyCategory.homMk (f.map U).toTruncated →
          IsUniversalArrow (fibreMap U hp' s') a') :
    ∃ σ : N ⟶ vertArrows r (𝟙 N) U, σ ≫ π₀ r (𝟙 N) U = 𝟙 N ∧
      (∀ n, IsInitialOver (π₀ r (𝟙 N) U) (σ.app _ n)) ∧
      (∀ n, IsInitialOver (π₀ (r ≫ ρ) (𝟙 N) U) ((σ ≫ toBase ρ).app _ n)) ∧
      ∀ (s : S _⦋0⦌) (n : (fibre (r ≫ ρ) s : SSet.{u}) _⦋0⦌),
        ∃ (x : (fibre p s : SSet.{u}) _⦋0⦌) (a : Edge n ((fibreMap U hp' s).app _ x)),
          (π₁ r (𝟙 N) U).app _ (σ.app _ n.1) = x.1 ∧
          SSet.yonedaEquiv (lift (SSet.const n.1) (𝟙 Δ[1]) ≫ unit σ) = a.edge.1 ∧
          IsUniversalArrow (fibreMap U hp' s) a := by
  subst hp'
  have := hq.1
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration (r ≫ ρ)
  have := innerFibration_π₀ (q := r ≫ ρ) (f₀ := 𝟙 N) (f₁ := U)
  let pt : ∀ n : N _⦋0⦌, (fibre (r ≫ ρ) ((r ≫ ρ).app _ n) : SSet.{u}) _⦋0⦌ :=
    fun n => ⟨n, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  choose x a har hau hat using fun n => hfree _ (pt n)
  have hqs : ∀ (n : N _⦋0⦌), (r ≫ ρ).app _ (a n).edge.1 = S.σ 0 ((r ≫ ρ).app _ n) := fun n => by
    rw [NatTrans.comp_app_apply, har, σ_naturality_apply]
    rfl
  have hval : ∀ n : N _⦋0⦌, ∃ z : (vertArrows r (𝟙 N) U) _⦋0⦌,
      (π₀ r (𝟙 N) U).app _ z = n ∧ (π₁ r (𝟙 N) U).app _ z = (x n).1 ∧
      cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) =
        (a n).edge.1 ∧
      IsInitialOver (π₀ (r ≫ ρ) (𝟙 N) U) ((toBase ρ).app _ z) := fun n => by
    obtain ⟨z, hz₀, hz₁, hza⟩ := exists_vertex_of_source (q := r) n (x n).1
      ((a n).map (fibre (r ≫ ρ) _).ι) (har n)
    refine ⟨z, hz₀, hz₁, hza, ?_⟩
    refine isInitialOver_of_isFibrewiseInitialOver
      (𝒵 := IsTransportEdge (IsCoCartesianEdge (r ≫ ρ)) (IsCoCartesianEdge (U ≫ r ≫ ρ)))
      (by
        rw [show π₀ (r ≫ ρ) (𝟙 N) U ≫ r ≫ ρ = π₀ (r ≫ ρ) (𝟙 N) U ≫ 𝟙 N ≫ r ≫ ρ by
          rw [Category.id_comp]]
        exact vertArrows.hasForwardTransport (by rw [Category.id_comp]; exact hq.hasForwardTransport)
          hp.hasForwardTransport hq.hasForwardTransport (fun _ h => h) hU)
      hq.hasForwardTransport
      (fun w => ⟨by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hq.1 _,
        by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hp.1 _⟩)
      (fun _ h => h.1) (fun z' ee hee => ?_)
    let n' := (π₀ (r ≫ ρ) (𝟙 N) U).app _ z'
    let x' := (π₁ (r ≫ ρ) (𝟙 N) U).app _ z'
    let s' := (r ≫ ρ).app _ n'
    have hz₂₀ : (π₀ (r ≫ ρ) (𝟙 N) U).app _ ((toBase ρ).app _ z) = n :=
      (congrArg (fun φ : vertArrows r (𝟙 N) U ⟶ N => φ.app _ z) (toBase_π₀ ρ)).trans hz₀
    have hz₂₁ : (π₁ (r ≫ ρ) (𝟙 N) U).app _ ((toBase ρ).app _ z) = (x n).1 :=
      (congrArg (fun φ : vertArrows r (𝟙 N) U ⟶ M => φ.app _ z) (toBase_π₁ ρ)).trans hz₁
    have hxs : (U ≫ r ≫ ρ).app _ x' = s' := by
      simpa [s', n', x'] using congrArg
        (fun φ : vertArrows (r ≫ ρ) (𝟙 N) U ⟶ S => φ.app _ z')
        (π₁_comp_eq (q := r ≫ ρ) (f₀ := 𝟙 N) (f₁ := U))
    let ev := cylinderEdge (arrow (SSet.const (X := Δ[0]) z')) (stdSimplex.obj₀Equiv.symm 0)
    let a' : Edge n' (U.app _ x') := Edge.mk ev
      ((δ_one_cylinderEdge _ _).trans (by rw [endIncl_zero_arrow]; simp [n']))
      ((δ_zero_cylinderEdge _ _).trans (by rw [endIncl_one_arrow]; simp [x']))
    have hev : (r ≫ ρ).app _ ev = S.σ 0 s' := by
      rw [← cylinderEdge_comp, arrow_comp_proj, cylinderEdge_snd]
      refine congrArg _ ?_
      simp [n', s']
    let y : (fibre (r ≫ ρ) s' : SSet.{u}) _⦋0⦌ := ⟨n', (vertex_mem_fibre_iff _ _ _).2 rfl⟩
    let x'' : (fibre (U ≫ r ≫ ρ) s' : SSet.{u}) _⦋0⦌ := ⟨x', (vertex_mem_fibre_iff _ _ _).2 hxs⟩
    let e' : Edge y ((fibreMap U rfl s').app _ x'') :=
      Edge.mk ⟨ev, mem_fibre_of_app_eq (SimplexCategory.σ 0) hev⟩
        (Subtype.ext a'.src_eq) (Subtype.ext a'.tgt_eq)
    let c : Edge n n' := (ee.map (π₀ (r ≫ ρ) (𝟙 N) U)).ofEq hz₂₀ rfl
    let g : Edge (x n).1 x' := (ee.map (π₁ (r ≫ ρ) (𝟙 N) U)).ofEq hz₂₁ rfl
    refine isFibrewiseInitialOver_of_isUniversalArrow z' e' rfl rfl rfl
      (hat n s' y x'' e' c g hee.1 hee.2 ?_)
    refine homMk_square_congr ?_ ?_ ?_ ?_ (homMk_square_of_edge ee
      (((a n).map (fibre (r ≫ ρ) _).ι).ofEq hz₂₀.symm (congrArg (U.app _) hz₂₁.symm)) a' ?_ rfl)
    · rfl
    · rfl
    · rfl
    · rfl
    · refine Eq.trans ?_ hza
      rw [← SSet.const_comp, arrow_toBase]
  choose m hm₀ hm₁ hma hinit using hval
  obtain ⟨σ, hσ, hσπ⟩ := IsInitialOver.exists_extension_vertices
    (π := π₀ r (𝟙 N) U) m (𝟙 N) hm₀ fun n => isInitialOver_of_toBase ρ (hinit n)
  refine ⟨σ, hσπ, fun n => (hσ n).symm ▸ isInitialOver_of_toBase ρ (hinit n),
    fun n => by rw [NatTrans.comp_app_apply, hσ]; exact hinit n, fun s ⟨n, hn⟩ => ?_⟩
  obtain rfl := (vertex_mem_fibre_iff _ _ _).1 hn
  refine ⟨x n, a n, ?_, ?_, hau n⟩
  · rw [hσ, hm₁]
  · rw [yonedaEquiv_component_unit, hσ]
    exact hma n

end InfinityCat.vertArrows
