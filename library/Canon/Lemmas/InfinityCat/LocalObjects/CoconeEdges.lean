import Canon.InfinityFoundations.LocalObject
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.LocalObjects.ColimitComparison
import Canon.Lemmas.InfinityCat.LocalObjects.MappingSpace
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Edges that test cocones

Given cocones under diagrams that have colimits, the comparisons from the colimits form a set of
edges.  An object is local for it exactly when its fat slice is orthogonal to the bases of the
cones of the cocones, and a functor that keeps the colimit cocones inverts these edges exactly
when it carries the cocones to colimit cocones.

See more: Lurie, *Higher topos theory*, Section 5.5.4.

## Main results

* `InfinityCat.isColimitCocone_of_comparison`: an invertible comparison.
* `InfinityCat.exists_edges_of_cocones`
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {C D U : SSet.{u}}

/-- The image of the diagram of a cocone is the diagram of the image of the cocone. -/
theorem coneDesc_comp (h : U ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (hx : ι₁ ≫ h = SSet.const x) (F : C ⟶ D)
    (hxF : ι₁ ≫ h ≫ F = SSet.const (F.app _ x)) :
    coneDesc h x hx ≫ F = coneDesc (h ≫ F) (F.app _ x) hxF := by
  refine (IsPushout.of_hasPushout (ι₁ : U ⟶ U ⊗ Δ[1])
    (stdSimplex.isTerminalObj₀.from U)).hom_ext ?_ ?_
  · simp only [coneDesc, pushout.inl_desc, pushout.inl_desc_assoc]
  · simp only [coneDesc, pushout.inr_desc, pushout.inr_desc_assoc, const_comp]

/-- **An invertible comparison.**  A cocone that a family of cocones, constant on the diagram,
joins to a colimit cocone with invertible component at the vertices is a colimit cocone. -/
theorem isColimitCocone_of_comparison [Quasicategory D] {hc h : U ⊗ Δ[1] ⟶ D} {c x : D _⦋0⦌}
    (hhc : IsColimitCocone hc c) (hcx : ι₁ ≫ hc = SSet.const c) (hx : ι₁ ≫ h = SSet.const x)
    {p : U ⟶ D} (P : cone U ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ P = coneDesc hc c hcx)
    (h₁ : ι₁ ≫ P = coneDesc h x hx) (hb : coneBase U ▷ Δ[1] ≫ P = fst _ _ ≫ p)
    (hinv : D.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const (coneTop U)) (𝟙 Δ[1]) ≫ P))) :
    IsColimitCocone h x := by
  let inlU : U ⊗ Δ[1] ⟶ cone U :=
    pushout.inl (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U)
  have hp : ι₀ ≫ hc = p ∧ ι₀ ≫ h = p := by
    constructor
    · rw [← coneBase_coneDesc hc c hcx, ← h₀, ← ι₀_comp_assoc, hb, ι₀_fst_assoc]
    · rw [← coneBase_coneDesc h x hx, ← h₁, ← ι₁_comp_assoc, hb, ι₁_fst_assoc]
  obtain ⟨hpc, hph⟩ := hp
  let v : Δ[1] ⟶ D := lift (SSet.const (coneTop U)) (𝟙 Δ[1]) ≫ P
  let sw : (U ⊗ Δ[1]) ⊗ Δ[1] ⟶ cone U ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ inlU) (fst _ _ ≫ snd _ _)
  let G : (U ⊗ Δ[1]) ⊗ Δ[1] ⟶ D := sw ≫ P
  have htop : ∀ d (k : U.obj d), inlU.app d (k, endSimplex d 1) =
      (cone U).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (coneTop U) := fun d k => by
    refine (congrArg (fun φ : U ⟶ cone U => φ.app d k) pushout.condition).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (conePoint U) _ _)
    exact congrArg ((conePoint U).app d) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hG₀ : ι₀ ≫ G = fst _ _ ≫ p := by
    ext d ⟨k, t⟩
    exact congrArg (fun φ : U ⊗ Δ[1] ⟶ D => φ.app d (k, t)) hb
  have hG₁ : ι₁ ≫ G = snd _ _ ≫ v := by
    ext d ⟨k, t⟩
    exact congrArg (fun z => P.app d (z, t)) (htop d k)
  let E : (altSlice p) _⦋1⦌ := ⟨⟨G, v⟩, hG₀, hG₁⟩
  have hend : ∀ (i : Fin 2) (j : Fin 2), j = i.rev → ∀ (ι : cone U ⟶ cone U ⊗ Δ[1]),
      ι = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) → ∀ (hh : U ⊗ Δ[1] ⟶ D)
      (y : D _⦋0⦌) (hy : ι₁ ≫ hh = SSet.const y) (hp' : ι₀ ≫ hh = p),
      ι ≫ P = coneDesc hh y hy → (altSlice p).δ j E = altSlice.coconeVertexOf hh y hp' hy := by
    intro i j hji ι hι hh y hy hp' e
    have hδ : SSet.stdSimplex.δ j = (SSet.const (stdSimplex.obj₀Equiv.symm i) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
      subst hji
      fin_cases i <;> [exact stdSimplex.δ_one_eq_const; exact stdSimplex.δ_zero_eq_const]
    subst hι
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change (U ◁ SSet.stdSimplex.δ j) ▷ Δ[1] ≫ G = fst U Δ[0] ▷ Δ[1] ≫ hh
      ext d ⟨⟨k, o⟩, t⟩
      rw [hδ]
      refine Eq.trans ?_ (congrArg (fun φ : U ⊗ Δ[1] ⟶ D => φ.app d (k, t))
        ((congrArg (inlU ≫ ·) e).trans (pushout.inl_desc _ _ _)))
      exact congrArg (fun s => P.app d (inlU.app d (k, t), s)) (SSet.stdSimplex.ext _ _ fun _ => rfl)
    · change SSet.stdSimplex.δ j ≫ v = SSet.const y
      ext d o
      rw [hδ]
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ D => φ.app d o)
        ((congrArg (conePoint U ≫ ·) e).trans (pushout.inr_desc _ _ _)))
      refine congrArg (P.app d) (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun _ => rfl))
      refine Eq.trans ?_ (congrArg ((conePoint U).app d)
        (SSet.stdSimplex.ext (SSet.stdSimplex.const 0 0 d) o fun _ =>
          Subsingleton.elim (α := Fin 1) _ _))
      refine Eq.trans ?_ (congrArg ((conePoint U).app d)
        (SSet.stdSimplex.ext ((Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 0)) _ fun _ => rfl))
      exact (NatTrans.naturality_apply (conePoint U) _ _).symm
  let E' : Edge (altSlice.coconeVertexOf hc c hpc hcx) (altSlice.coconeVertexOf h x hph hx) :=
    Edge.mk E (hend 0 1 rfl ι₀ rfl hc c hcx hpc h₀) (hend 1 0 rfl ι₁ rfl h x hx hph h₁)
  obtain ⟨I⟩ := (altSlice.leftFibrations_forget p).isInvertibleEdge_of_map (e := E) hinv
  have hs := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf hc c hpc hcx).1 hhc
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hph hx).2 ?_
  exact E'.tgt_eq ▸ IsStronglyInitial.of_invStruct (E'.src_eq.symm ▸ hs) I

/-- **Edges testing cocones.**  Cocones `h i` under diagrams with colimits give edges `s i` such
that the objects local for them are those whose slices are orthogonal to the bases of the cones of
the cocones, and that a functor keeping the colimits inverts them exactly when it carries the
cocones to colimit cocones.  Each edge is the projection of an edge of the slice from a colimit
cocone to the cocone tested. -/
theorem exists_edges_of_cocones [Quasicategory C] {ι : Type v} (U : ι → SSet.{u})
    (h : ∀ i, U i ⊗ Δ[1] ⟶ C) (x : ι → C _⦋0⦌) (hx : ∀ i, ι₁ ≫ h i = SSet.const (x i))
    (hcol : ∀ i, ∃ (hc : U i ⊗ Δ[1] ⟶ C) (c : C _⦋0⦌),
      ι₀ ≫ h i = ι₀ ≫ hc ∧ IsColimitCocone hc c) :
    ∃ s : ι → C _⦋1⦌,
      (∀ z, IsLocalObject (Set.range s) z ↔
        ∀ i, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
          (coneDesc (h i) (x i) (hx i)) (coneBase (U i))) ∧
      (∀ (D : SSet.{u}) [Quasicategory D] (F : C ⟶ D),
        (∀ i (hc : U i ⊗ Δ[1] ⟶ C) (c : C _⦋0⦌), ι₀ ≫ h i = ι₀ ≫ hc → IsColimitCocone hc c →
          IsColimitCocone (hc ≫ F) (F.app _ c)) →
        ∀ i, (D.IsInvertibleEdge (F.app _ (s i)) ↔ IsColimitCocone (h i ≫ F) (F.app _ (x i)))) ∧
      ∀ i, ∃ (hc : U i ⊗ Δ[1] ⟶ C) (c : C _⦋0⦌) (hcx : ι₁ ≫ hc = SSet.const c)
        (hp : ι₀ ≫ h i = ι₀ ≫ hc)
        (e : Edge (altSlice.coconeVertex hc c hcx)
          (altSlice.coconeVertexOf (h i) (x i) hp (hx i))),
        IsColimitCocone hc c ∧ s i = (e.map (altSlice.forget _)).edge := by
  choose hc c hp hhc using hcol
  choose hcx hE using fun i => (hhc i).exists_edge_coconeVertexOf (hp i) (hx i)
  let E := fun i => (hE i).some
  choose P hP₀ hP₁ hPb hPv using fun i => exists_comparisonCylinder (hcx i) (hx i) (hp i) (E i)
  let v : ∀ i, Edge (c i) (x i) := fun i => ((E i).map (altSlice.forget _)).ofEq
    (SSet.yonedaEquiv_const (c i)) (SSet.yonedaEquiv_const (x i))
  replace hPv : ∀ i, lift (SSet.const (coneTop (U i))) (𝟙 Δ[1]) ≫ P i =
      SSet.yonedaEquiv.symm (v i).edge := hPv
  refine ⟨fun i => (v i).edge, fun z => ?_, fun D _ F hF i => ?_,
    fun i => ⟨hc i, c i, hcx i, hp i, E i, hhc i, rfl⟩⟩
  · rw [isLocalObject_iff_isOrth, Set.forall_mem_range]
    refine forall_congr' fun i => ?_
    rw [← hPv i, ← hP₁ i]
    exact ((LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_coneBase_iff (P i) _ (hPb i)
      (hP₀ i ▸ isOrth_coneBase (hc i) (c i) (hhc i) (hhc i).1 z)).symm
  · have hFc := hF i (hc i) (c i) (hp i) (hhc i)
    have hFx : ι₁ ≫ h i ≫ F = SSet.const (F.app _ (x i)) := by
      rw [reassoc_of% (hx i), const_comp]
    have e₀ : ι₀ ≫ P i ≫ F = coneDesc (hc i ≫ F) (F.app _ (c i)) hFc.1 := by
      rw [reassoc_of% (hP₀ i), coneDesc_comp]
    have e₁ : ι₁ ≫ P i ≫ F = coneDesc (h i ≫ F) (F.app _ (x i)) hFx := by
      rw [reassoc_of% (hP₁ i), coneDesc_comp]
    have eb : coneBase (U i) ▷ Δ[1] ≫ P i ≫ F = fst _ _ ≫ ι₀ ≫ hc i ≫ F := by
      rw [reassoc_of% (hPb i)]
    have ev : lift (SSet.const (coneTop (U i))) (𝟙 Δ[1]) ≫ P i ≫ F =
        SSet.yonedaEquiv.symm ((v i).map F).edge := by
      rw [reassoc_of% (hPv i), SSet.yonedaEquiv_symm_comp]
      rfl
    refine ⟨fun hinv => isColimitCocone_of_comparison hFc hFc.1 hFx (P i ≫ F) e₀ e₁ eb ?_,
      fun hh => ?_⟩
    · rw [ev, Equiv.apply_symm_apply]
      exact hinv
    · have key : ∀ z : D _⦋0⦌, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ D))
          (SSet.yonedaEquiv.symm ((v i).map F).edge)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := fun z => ev ▸
        ((LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_coneBase_iff (P i ≫ F) _ eb
          (e₀ ▸ isOrth_coneBase (hc i ≫ F) _ hFc hFc.1 z)).1
            (e₁ ▸ isOrth_coneBase (h i ≫ F) _ hh hFx z)
      exact IsOrth.isInvertibleEdge ((v i).map F) (key _) (key _)

end InfinityCat
