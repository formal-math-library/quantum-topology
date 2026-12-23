import Canon.Lemmas.InfinityCat.IndEquivalence.Completions
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopy
import Canon.Lemmas.FurtherNotions.YonedaRigid.ValueUniversal

/-!
# Functors between Ind-completions

An element of a functor from an Ind-completion of `A` to spaces is universal if it is so on `A` and
the functor preserves small filtered colimits.  So a functor between Ind-completions of `A` that
preserves small filtered colimits and is the identity on `A` is an equivalence.

See more: J. Lurie, *Higher topos theory*, Proposition 5.3.5.10.

## Main results

* `InfinityCat.IsIndCompletion.isUniversalArrow_of_comp`: universal elements.
* `InfinityCat.IsFilteredExtension.isEquivalence`: functors between Ind-completions.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SimplicialCategory SatakeTheory FurtherNotions.YonedaRigid

namespace InfinityCat

/-- A transformation of functors to spaces is invertible if it takes a universal element of the one
to a universal element of the other. -/
theorem isInvertibleTransformation_of_isUniversalArrow {K : SSet.{u + 1}} [Quasicategory K]
    {F G : K ⟶ kanComplexNerve.{u}} {a : K _⦋0⦌}
    {r : SSet.Edge kanComplexNerve.point.{u} (F.app _ a)}
    {e : SSet.Edge kanComplexNerve.point.{u} (G.app _ a)} (hr : IsUniversalArrow F r)
    (he : IsUniversalArrow G e) {h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u}} (h₀ : ι₀ ≫ h = F)
    (h₁ : ι₁ ≫ h = G) (s : SSet.Edge.CompStruct r (MapEdge.component h h₀ h₁ a) e) :
    IsInvertibleTransformation h := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  have hF := (evalAt_app_diagramVertex F a).symm
  have hG := (evalAt_app_diagramVertex G a).symm
  have hr' := YonedaEvaluation.isUniversalArrow_evalAt hr (r.ofEq rfl hF) rfl
  have he' := YonedaEvaluation.isUniversalArrow_evalAt he (e.ofEq rfl hG) rfl
  let g := FurtherNotions.YonedaRigid.homotopyEdge h h₀ h₁
  have hg : Nonempty (SSet.Edge.CompStruct (r.ofEq rfl hF) (g.map (evalAt _ a)) (e.ofEq rfl hG)) :=
    ⟨SSet.Edge.CompStruct.mk s.simplex s.d₂ (s.d₀.trans (evalAt_app_homotopyEdge h h₀ h₁ a).symm)
      s.d₁⟩
  obtain ⟨l, hl⟩ := he'.exists_compStruct (r.ofEq rfl hF)
  have hi : IsInvertibleEdge g := (isInvertibleEdge_iff_edge g).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk g).2
      ⟨_, hr'.homMk_comp_eq_id hg hl, he'.homMk_comp_eq_id hl hg⟩)
  exact fun b => isInvertibleEdge_of_edge_eq (evalAt_app_homotopyEdge h h₀ h₁ b)
    (hi.map (evalAt _ b))

/-- **Universal elements of functors on an Ind-completion.**  Let the functor `G` to spaces preserve
small filtered colimits.  An element of its value at an object of `A` is universal if it is so for
the restriction to `A`. -/
theorem IsIndCompletion.isUniversalArrow_of_comp {A I : SSet.{u + 1}} {j : A ⟶ I}
    (hj : IsIndCompletion.{u} j) {a : A _⦋0⦌} {R : I ⟶ kanComplexNerve.{u}}
    {r : SSet.Edge kanComplexNerve.point.{u} (R.app _ (j.app _ a))} (hr : IsUniversalArrow R r)
    {G : I ⟶ kanComplexNerve.{u}} (hG : PreservesFilteredColimits.{u} G)
    {e : SSet.Edge kanComplexNerve.point.{u} (G.app _ (j.app _ a))}
    (he : IsUniversalArrow (d := a) (j ≫ G) e) : IsUniversalArrow G e := by
  obtain ⟨_, _, -, hff, hc, hgen⟩ := hj
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  have hr' := YonedaEvaluation.isUniversalArrow_evalAt hr
    (r.ofEq rfl (evalAt_app_diagramVertex R (j.app _ a)).symm) rfl
  obtain ⟨h, h₀, h₁, s⟩ := exists_component_eq (η := r) (g := G) rfl hr' e
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 s
  have hcomp : ∀ b : A _⦋0⦌, lift (SSet.const b) (𝟙 Δ[1]) ≫ j ▷ Δ[1] ≫ h =
      lift (SSet.const (j.app _ b)) (𝟙 Δ[1]) ≫ h := fun b => by
    rw [lift_whiskerRight_assoc, const_comp]
  have hA := isInvertibleTransformation_of_isUniversalArrow (a := a) (F := j ≫ R) (G := j ≫ G)
    (hr.comp_fullyFaithful hff.toInfinityCat) he (by rw [ι₀_comp_assoc, h₀])
    (by rw [ι₁_comp_assoc, h₁]) (SSet.Edge.CompStruct.mk s.simplex s.d₂
      (s.d₀.trans (congrArg SSet.yonedaEquiv (hcomp a).symm)) s.d₁)
  refine hr.comp_component h₀ h₁ (hgen _ (fun b => ?_) fun K hK p c hf hcol hp => ?_) s
  · have := hA b
    rwa [hcomp] at this
  · refine IsColimitCocone.isInvertibleEdge_component h (isColimitCocone_of_sset hcol).1 ?_ ?_
      fun k => ?_
    · rw [h₀]
      exact (mapsToColimit_iff_isColimitCocone _ c).1
        (hr.mapsToColimit_of_isCardinalCompact (hc a) hK hf hcol)
    · rw [h₁]
      exact (mapsToColimit_iff_isColimitCocone _ c).1 (hG K hK p c hf hcol)
    · rw [ι₀_coconeCylinder]
      exact hp k

/-- The objects of an infinity-category equivalent to a coherent nerve represent functors to
spaces. -/
theorem IsEquivalence.exists_isUniversalArrow {C : Type (v + 1)} [Category.{v} C]
    [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)] {D : SSet.{v + 1}}
    {E : D ⟶ SimplicialNerve C} (hE : IsEquivalence E) (x : D _⦋0⦌) :
    ∃ (R : D ⟶ kanComplexNerve.{v}) (r : SSet.Edge kanComplexNerve.point.{v} (R.app _ x)),
      IsUniversalArrow R r := by
  have := hE.1
  have := hE.2.1
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨V, hV⟩ := CoherentNerve.exists_eq_vertexOf (E.app _ x)
  obtain ⟨e, -, he⟩ := CoherentNerve.exists_isUniversalArrow_identityEdge V
  exact ⟨E ≫ CoherentNerve.mapOfEnriched (CoherentNerve.mapsOutFunctor V), _,
    IsUniversalArrow.comp_fullyFaithful hE.isFullyFaithful_mapSpace
      (he.of_endpoints_eq rfl hV.symm (e.ofEq rfl (congrArg _ hV.symm)) rfl)⟩

/-- **Functors between Ind-completions** of `A` that preserve small filtered colimits and are the
identity on `A` are equivalences.  The Ind-completions are equivalent to coherent nerves. -/
theorem IsFilteredExtension.isEquivalence {C C' : Type (u + 1)} [Category.{u} C]
    [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)] [Category.{u} C']
    [SimplicialCategory C'] [∀ X Y : C', KanComplex (sHom X Y)] {A I D : SSet.{u + 1}} {j : A ⟶ I}
    {f : A ⟶ D} {F : I ⟶ D} (hF : IsFilteredExtension.{u} j f F) (hj : IsIndCompletion.{u} j)
    (hf : IsIndCompletion.{u} f) {E : I ⟶ SimplicialNerve C} (hE : IsEquivalence E)
    {E' : D ⟶ SimplicialNerve C'} (hE' : IsEquivalence E') : IsEquivalence F := by
  have := hj.1
  have := hj.2.1
  have := hf.2.1
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨h, h₀, h₁, hh⟩ := hF.2.symm
  have hfull : IsFullEmbedding F := by
    refine isFullEmbedding_of_generates (E := kanComplexNerve.{u}) F
      (S := Set.range fun a : A _⦋0⦌ => j.app _ a) ?_ fun P hP hcl =>
        hj.generates_range _ hP fun K hK p c hfil hcol hp => ?_
    · rintro x ⟨a, rfl⟩
      obtain ⟨R, r, hr⟩ := hE.exists_isUniversalArrow (j.app _ a)
      obtain ⟨U, e₀, he₀⟩ := hE'.exists_isUniversalArrow (f.app _ a)
      obtain ⟨γ, hγ⟩ : ∃ γ : SSet.Edge (f.app _ a) (F.app _ (j.app _ a)),
        MapEdge.component h h₀ h₁ a = γ := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e : SSet.Edge kanComplexNerve.point.{u} (U.app _ (F.app _ (j.app _ a))),
          Truncated.HomotopyCategory.homMk e.toTruncated =
            Truncated.HomotopyCategory.homMk e₀.toTruncated ≫
              Truncated.HomotopyCategory.homMk (γ.map U).toTruncated := TwoCells.exists_homMk_eq _
      have : IsIso (Truncated.HomotopyCategory.homMk γ.toTruncated) :=
        hγ ▸ (MapEdge.isInvertibleTransformation_iff_at h h₀ h₁ a).1 (hh a)
      obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 he.symm
      refine ⟨U, _, e, hj.isUniversalArrow_of_comp hr (fun K hK p c hfil hcol =>
        (hF.1 K hK p c hfil hcol).comp fun d hd => he₀.mapsToColimit_of_isCardinalCompact
          (hf.2.2.2.2.1 a) hK hfil hd) ?_, he₀.of_homMk_eq γ he.symm⟩
      exact (he₀.comp_fullyFaithful hf.2.2.2.1.toInfinityCat).comp_component (h := h ≫ U)
        (G' := j ≫ F ≫ U) (by rw [← Category.assoc, h₀])
        (by rw [← Category.assoc, h₁, Category.assoc]) (hh.image U)
        (SSet.Edge.CompStruct.mk s.simplex s.d₂
          (s.d₀.trans (congrArg (fun γ => U.app _ γ.edge) hγ.symm)) s.d₁)
    · refine hcl K _ _ (isColimitCocone_of_sset hcol)
        ((mapsToColimit_iff_isColimitCocone _ c).1 (hF.1 K hK p c hfil hcol)) fun k => ?_
      rw [ι₀_coconeCylinder]
      exact hp k
  refine hfull.isEquivalence_of_imageClosure_eq_univ (Set.eq_univ_of_forall
    (hf.generates_range _ ?_ fun K hK p c hfil hcol hp =>
      FurtherNotions.AccessibleNerve.coconeApex_mem_imageClosure hfull
        (fun K hK hfil p => hj.2.2.1 K hK p hfil) hF.1 hK hfil hcol hp))
  rintro x ⟨a, rfl⟩
  exact ⟨j.app _ a, nonempty_hoObj_iso_of_areNaturallyEquivalent hF.2 a⟩

end InfinityCat
