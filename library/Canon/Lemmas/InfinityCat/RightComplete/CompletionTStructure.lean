import Canon.Lemmas.InfinityCat.FullInclusionClasses
import Canon.Lemmas.InfinityCat.RightComplete.CappedTowers
import Canon.Lemmas.InfinityCat.RightComplete.CompletionSuspension
import Canon.Lemmas.InfinityCat.Stable.FibreSuspension
import Canon.Lemmas.InfinityCat.Stable.Powers

/-!
# The t-structure of the right completion

The towers with connective terms and those with coconnective terms form a t-structure on the right
completion.

See more: Lurie, *Higher algebra*, Proposition 1.2.1.17.

## Main results

* `InfinityCat.isTStructure_rightCompletion`: the t-structure.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- An edge of diagrams is invertible if all its values are. -/
theorem isInvertibleEdge_of_evalAt {K : SSet.{u}} [Quasicategory C]
    {a b : ((ihom K).obj C) _⦋0⦌} {g : Edge a b}
    (hg : ∀ k, IsInvertibleEdge (g.map (SSet.evalAt C k))) : IsInvertibleEdge g := by
  let θ := SSet.yonedaEquiv.symm g.edge
  have h := isInvertibleEdge_curry_of_components (MonoidalClosed.uncurry θ) fun k => by
    rw [← comp_evalAt, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (isInvertibleEdge_iff_edge _).1 (hg k)
  rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply] at h
  exact (isInvertibleEdge_iff_edge _).2 h

variable {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
include h

/-- A truncation edge to an object of the degrees in question is invertible. -/
theorem IsTruncationEdge.isInvertibleEdge {k : ℤ} {x y : C _⦋0⦌} {e : Edge x y}
    (he : IsTruncationEdge C P Q k (SSet.yonedaEquiv.symm e.edge))
    (hy : y ∈ connectiveFrom C P (-k)) : IsInvertibleEdge e := by
  have := h.isStableCategory.quasicategory
  obtain ⟨hx, H⟩ := (isTruncationEdge_iff_bijective h k e).1 he
  obtain ⟨s, hs⟩ := (H y hy).2 (𝟙 _)
  exact (CoreKan.isInvertibleEdge_iff_isIso e).2 ⟨s, (H x hx).1 ((Category.assoc _ _ _).trans
    (((congrArg (_ ≫ ·) hs).trans (Category.comp_id _)).trans (Category.id_comp _).symm)), hs⟩

/-- The fibre of a truncation edge is a loop of its cofibre. -/
theorem IsTruncationEdge.fibre_mem {k : ℤ} {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hpb : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (he : IsTruncationEdge C P Q k
      (SSet.yonedaEquiv.symm (z.app _ (unitSquareEdge 1 0 1 1).edge))) :
    z.app _ (unitSquareVertex 0 0) ∈ coconnectiveUpTo C Q (-(k + 2)) := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  obtain ⟨F, ⟨hF₀, hFp⟩, hFe, -, hF₁⟩ := he
  obtain ⟨s, hs, hs₀, hs₁⟩ := exists_suspensionSquare_of_nullPushouts hz
    ((hC.pullback_iff_pushout _ _ hz).1 hpb) ((yonedaEquiv_upperEdge (homOfVertex F)).symm.trans
      ((congrArg SSet.yonedaEquiv hFe).trans (Equiv.apply_symm_apply _ _))) hF₀ hFp
  have hsus : IsSuspension C (z.app _ (unitSquareVertex 0 0)) (squareCorner C F 1 1) :=
    ⟨diagramVertex s, hs, by rwa [squareCorner, homOfVertex_diagramVertex_eq],
      by rwa [squareCorner, homOfVertex_diagramVertex_eq]⟩
  refine (hsus.mem_connectiveFrom_iff hC (P := Q) (-(k + 2))).1 ?_
  rwa [show -(k + 2) + 1 = -(k + 1) by ring]

/-- The coreflection of a tower with terms of degree at most `m` has terms of degree at most `m`. -/
theorem IsCoreflector.evalAt_mem_coconnectiveUpTo
    {T : (ihom (nerve (ULift.{u} ℤ))).obj C ⟶ (fullSubcomplex _ (connectiveTowers P) : SSet.{u})}
    (hT : IsCoreflector T) {m : ℤ} {X : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌}
    (hX : ∀ k, (SSet.evalAt C k).app _ X ∈ coconnectiveUpTo C Q m) (k) :
    (SSet.evalAt C k).app _ (T.app _ X).1 ∈ coconnectiveUpTo C Q m := by
  have := h.isStableCategory.quasicategory
  obtain ⟨a, g, hg, hcor⟩ := exists_isCoreflectionArrow_tower h X
  obtain ⟨e, he⟩ := hT.exists_isInvertibleEdge hcor
  have := (CoreKan.isInvertibleEdge_iff_isIso _).1 (he.map (SSet.evalAt C k))
  exact (FurtherTheory.isTStructure_degree h m).coconnective_of_iso ⟨@asIso _ _ _ _ _ this⟩
    ((hg k).mem_coconnectiveUpTo h (hX k))

omit h in
/-- A class of objects closed under isomorphism is its shift by zero. -/
theorem mem_connectiveFrom_zero_iff {W : Set (C _⦋0⦌)}
    (hW : ∀ {x y : C _⦋0⦌}, Nonempty (hoObj x ≅ hoObj y) → x ∈ W → y ∈ W) {n : ℤ} (hn : n = 0)
    {x : C _⦋0⦌} : x ∈ connectiveFrom C W n ↔ x ∈ W := by
  subst hn
  exact ⟨fun ⟨_, hy, i⟩ => hW i hy, fun hx => ⟨x, hx, ⟨Iso.refl _⟩⟩⟩

/-- The terms of a capped truncation tower are the covers in degrees at least zero, as edges. -/
theorem isTruncationEdge_component_capTo {G : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌}
    (hG : G ∈ truncationTowers P Q) (k : (nerve (ULift.{u} ℤ)) _⦋0⦌) :
    IsTruncationEdge C P Q 0 (SSet.yonedaEquiv.symm
      ((MapEdge.component (reindexTransformation C capTo) rfl (ι₁_reindexTransformation_id _) G).map
        (SSet.evalAt C k)).edge) := by
  refine (congrArg (IsTruncationEdge C P Q 0) ?_).mpr (isTruncationEdge_capTo h hG k)
  exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_comp
    (lift (SSet.const G) (𝟙 Δ[1]) ≫ reindexTransformation C capTo) (SSet.evalAt C k)).symm)

/-- A truncation tower with connective terms is equivalent to the capped tower. -/
theorem isInvertibleEdge_capTo {G : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌}
    (hG : G ∈ truncationTowers P Q) (hP : ∀ k, (SSet.evalAt C k).app _ G ∈ P) :
    IsInvertibleEdge (MapEdge.component (reindexTransformation C capTo) rfl
      (ι₁_reindexTransformation_id _) G) := by
  have := h.isStableCategory.quasicategory
  exact isInvertibleEdge_of_evalAt fun k =>
    (isTruncationEdge_component_capTo h hG k).isInvertibleEdge h
      ((mem_connectiveFrom_zero_iff h.connective_of_iso neg_zero).2 (hP k))

/-- Capping a truncation tower whose terms have degree below zero gives a zero object. -/
theorem isZeroVertex_capTo {G : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌}
    (hG : G ∈ truncationTowers P Q)
    (hQ : ∀ k, (SSet.evalAt C k).app _ G ∈ coconnectiveUpTo C Q (-1)) :
    IsZeroVertex _ ((ι₀ ≫ reindexTransformation C capTo).app _ G) := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  refine isZeroVertex_of_evalAt fun k => isZeroVertex_of_subsingleton hC ?_
  have hk := isTruncationEdge_component_capTo h hG k
  exact (SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff h _ _).1
    (hk.mem_coconnectiveUpTo h (hQ k)) _ ((isTruncationEdge_iff_bijective h _ _).1 hk).1

/-- In the right completion there is at most one map from a tower with connective terms to one with
terms of degree below zero. -/
theorem subsingleton_hom_rightCompletion {x y : (rightCompletion C P Q : SSet.{u}) _⦋0⦌}
    (hx : ∀ k, (SSet.evalAt C k).app _ x.1 ∈ P)
    (hy : ∀ k, (SSet.evalAt C k).app _ y.1 ∈ coconnectiveUpTo C Q (-1)) :
    Subsingleton (hoObj x ⟶ hoObj y) := by
  have := h.isStableCategory.quasicategory
  have : Quasicategory (rightCompletion C P Q : SSet.{u}) := quasicategory_fullSubcomplex _
  refine ⟨fun f g => ?_⟩
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq g
  refine (isFullInclusion_infinityCat_fullSubcomplex _).homMk_eq_of_map ?_
  have ho := isZeroVertex_capTo h ((vertex_mem_fullSubcomplex_iff _).1 y.2) hy
  have hc := (CoreKan.isInvertibleEdge_iff_isIso _).1
    (isInvertibleEdge_capTo h ((vertex_mem_fullSubcomplex_iff _).1 x.2) hx)
  have sq := fun c : Edge x y => homMk_component_square (reindexTransformation C capTo) rfl
    (ι₁_reindexTransformation_id _) (c.map (rightCompletion C P Q).ι)
  have hab := (sq a).trans ((congrArg (· ≫ _) (homMk_eq_of_isStronglyFinal
    ((isStronglyFinal_iff_isHomTerminal _).2 ho.2) _ _)).trans (sq b).symm)
  exact (@cancel_epi _ _ _ _ _ _ hc.epi_of_iso _ _).1 hab

omit h in
variable (P Q) in
/-- The objects of the right completion whose terms all lie in a given class. -/
abbrev termMembers (W : Set (C _⦋0⦌)) : Set ((rightCompletion C P Q : SSet.{u}) _⦋0⦌) :=
  {x | ∀ k, (SSet.evalAt C k).app _ x.1 ∈ W}

/-- Every object of the right completion is an extension of one with terms of degree below zero by
one with connective terms. -/
theorem exists_triangle_rightCompletion (x : (rightCompletion C P Q : SSet.{u}) _⦋0⦌) :
    ∃ F : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj (rightCompletion C P Q : SSet.{u})) _⦋0⦌,
      IsCoexactTriangle _ F ∧ squareCorner _ F 1 0 = x ∧
      squareCorner _ F 0 0 ∈ termMembers P Q P ∧
      ∃ y ∈ termMembers P Q Q, IsSuspension _ (squareCorner _ F 1 1) y := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  have hF := isStableCategory_ihom (nerve (ULift.{u} ℤ)) hC
  have := hF.quasicategory
  have hD := isStableCategory_rightCompletion h
  have := hD.quasicategory
  have hx := (vertex_mem_fullSubcomplex_iff _).1 x.2
  obtain ⟨T, hT⟩ := exists_isCoreflector_connectiveTowers h
  let g := MapEdge.component (reindexTransformation C capTo) rfl (ι₁_reindexTransformation_id _) x.1
  obtain ⟨z, hzg, hz₀, hpb⟩ := exists_nullPullback hF g
  have hz₁₀ : z.app _ (unitSquareVertex 1 0) = (ι₀ ≫ reindexTransformation C capTo).app _ x.1 :=
    ((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans ((congrArg _ hzg).trans g.src_eq)
  have hz₁₁ : z.app _ (unitSquareVertex 1 1) = x.1 :=
    ((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans ((congrArg _ hzg).trans g.tgt_eq)
  obtain ⟨w, hw, hw₀, hwpb⟩ := exists_coreflected_square_rightCompletion h hT z hz₀ hpb
    (hz₁₀ ▸ capped_mem_truncationTowers h hx) (hz₁₁ ▸ hx)
  have hw₀₀ : ∀ k, (SSet.evalAt C k).app _ (w.app _ (unitSquareVertex 0 0)).1 ∈
      coconnectiveUpTo C Q (-2) := fun k => by
    rw [hw]
    refine hT.evalAt_mem_coconnectiveUpTo h (fun k => ?_) k
    exact IsTruncationEdge.fibre_mem h (z := z ≫ SSet.evalAt C k) (isZeroVertex_evalAt_app hC hz₀ k)
      ((isPullbackSquare_iff_evalAt hC z (isZeroVertex_evalAt_app hC hz₀)).1 hpb k)
      ((congrArg (fun e => IsTruncationEdge C P Q 0 (SSet.yonedaEquiv.symm
        ((SSet.evalAt C k).app _ e))) hzg).mpr (isTruncationEdge_component_capTo h hx k))
  obtain ⟨r, s, hr₀, hrp, hr₀₀, hr₁₀, hs, hs₀, hs₁⟩ :=
    exists_suspensionSquare_of_nullPushout hD w hw₀ ((hD.pullback_iff_pushout _ _ hw₀).1 hwpb)
  have hsus : IsSuspension _ (w.app _ (unitSquareVertex 0 0)) (r.app _ (unitSquareVertex 1 1)) :=
    ⟨diagramVertex s, hs, by rwa [squareCorner, homOfVertex_diagramVertex_eq],
      by rwa [squareCorner, homOfVertex_diagramVertex_eq]⟩
  have hr₁₁ : ∀ k, (SSet.evalAt C k).app _ (r.app _ (unitSquareVertex 1 1)).1 ∈
      coconnectiveUpTo C Q (-1) := fun k =>
    ((hsus.evalAt_rightCompletion h (k := nerveEquiv.symm (ULift.up ((nerveEquiv k).down + 1)))
      rfl).mem_connectiveFrom_iff hC (P := Q) (-2)).2 (hw₀₀ _)
  have hcor : ∀ b v, z.app _ (unitSquareVertex 1 b) = v → v ∈ truncationTowers P Q →
      Nonempty (hoObj (w.app _ (unitSquareVertex 1 b)).1 ≅ hoObj v) := by
    rintro b v rfl hv
    rw [hw]
    exact (hT.nonempty_iso (truncationTowers_subset h hv)).map Iso.symm
  obtain ⟨i⟩ := vertexIso_fullSubcomplex (a := r.app _ (unitSquareVertex 1 0)) (b := x)
    (hr₁₀ ▸ hcor 1 _ hz₁₁ hx)
  obtain ⟨r', hr', hiso, hpo⟩ := exists_square_corner_eq r 1 0 i
  obtain ⟨y, hy⟩ := exists_isSuspension hD (r'.app _ (unitSquareVertex 1 1))
  refine ⟨diagramVertex r', ⟨?_, ?_⟩, ?_, fun k => ?_, y, fun k => ?_, ?_⟩
  · rw [squareCorner, homOfVertex_diagramVertex_eq]
    exact isZeroVertex_of_iso (hiso _).some hr₀
  · rw [homOfVertex_diagramVertex_eq]
    exact hpo hrp
  · rwa [squareCorner, homOfVertex_diagramVertex_eq]
  · rw [squareCorner, homOfVertex_diagramVertex_eq]
    refine h.connective_of_iso (nonempty_iso_hoObj_app ((rightCompletion C P Q).ι ≫ SSet.evalAt C k)
      (hiso (unitSquareVertex 0 0))) ?_
    refine h.connective_of_iso (nonempty_iso_hoObj_app (SSet.evalAt C k) ((hr₀₀ ▸ hcor 0 _ hz₁₀
      (capped_mem_truncationTowers h hx)).map Iso.symm)) ?_
    exact (mem_connectiveFrom_zero_iff h.connective_of_iso neg_zero).1
      ((isTruncationEdge_iff_bijective h _ _).1 (isTruncationEdge_component_capTo h hx k)).1
  · refine (mem_connectiveFrom_zero_iff h.coconnective_of_iso (neg_add_cancel 1)).1
      (((hy.evalAt_rightCompletion h
      (k := nerveEquiv.symm (ULift.up ((nerveEquiv k).down + 1))) rfl).mem_connectiveFrom_iff hC
        (P := Q) (-1)).2 ?_)
    exact (FurtherTheory.isTStructure_degree h (-1)).coconnective_of_iso (nonempty_iso_hoObj_app
      ((rightCompletion C P Q).ι ≫ SSet.evalAt C _) (hiso (unitSquareVertex 1 1))) (hr₁₁ _)
  · rwa [squareCorner, homOfVertex_diagramVertex_eq]

/-- **The t-structure of the right completion.** -/
theorem isTStructure_rightCompletion : IsTStructure (rightCompletion C P Q : SSet.{u})
    (termMembers P Q P) (termMembers P Q Q) where
  isStableCategory := isStableCategory_rightCompletion h
  connective_of_iso i hx k := h.connective_of_iso
    (nonempty_iso_hoObj_app ((rightCompletion C P Q).ι ≫ SSet.evalAt C k) i) (hx k)
  coconnective_of_iso i hx k := h.coconnective_of_iso
    (nonempty_iso_hoObj_app ((rightCompletion C P Q).ι ≫ SSet.evalAt C k) i) (hx k)
  connective_suspension hs hx k := h.connective_suspension (hs.evalAt_rightCompletion h
    (k := nerveEquiv.symm (ULift.up ((nerveEquiv k).down + 1))) rfl) (hx _)
  coconnective_loop hs hy k := h.coconnective_loop (hs.evalAt_rightCompletion h
    (l := nerveEquiv.symm (ULift.up ((nerveEquiv k).down - 1))) (sub_add_cancel _ _)) (hy _)
  hom_subsingleton hx hy hs := subsingleton_hom_rightCompletion h hx fun k =>
    ((hs.evalAt_rightCompletion h (l := nerveEquiv.symm (ULift.up ((nerveEquiv k).down - 1)))
      (sub_add_cancel _ _)).mem_connectiveFrom_iff h.isStableCategory (P := Q) (-1)).1
        ((mem_connectiveFrom_zero_iff h.coconnective_of_iso rfl).2 (hy _))
  exists_triangle := exists_triangle_rightCompletion h

end InfinityCat
