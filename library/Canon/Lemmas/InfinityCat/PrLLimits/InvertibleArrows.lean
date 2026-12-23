import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.PrRLimits.ArrowNaturality
import Canon.Lemmas.InfinityCat.PrRLimits.InitialHom

/-!
# The invertible arrows out of the values of a cocontinuous functor

The arrows out of the values of `F : C ⟶ D` that are invertible are those isomorphic to an
identity arrow.  If `F` is cocontinuous they are closed under small colimits, and a map from a
compact object to one of them factors through a compact one when `C` has compact generators.

## Main definitions and results

* `InfinityCat.arrowsFrom.invertibleVertices`: the vertices with invertible arrow.
* `InfinityCat.arrowsFrom.exists_invertibleEdge_idArrow`
* `InfinityCat.arrowsFrom.isClosedUnderSmallColimits_invertibleVertices`
* `InfinityCat.arrowsFrom.exists_factor_invertibleVertices`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.arrowsFrom

variable {C D K : SSet.{u}}

/-- The vertices of the arrows out of values of `F` whose arrow is invertible. -/
def invertibleVertices (F : C ⟶ D) : Set ((arrowsFrom F) _⦋0⦌) :=
  {v | IsInvertibleEdge (arrowsFromEdge v)}

variable [Quasicategory D] {F : C ⟶ D}

omit [Quasicategory D] in
/-- The arrow of a vertex is the component of the universal homotopy at it. -/
theorem edge_component_homotopy (v : (arrowsFrom F) _⦋0⦌) :
    (arrowsFromEdge v).edge =
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ homotopy (𝟙 (arrowsFrom F))) := by
  rw [component_eq_app_σ]
  rfl

omit [Quasicategory D] in
/-- The identity arrows are invertible. -/
theorem idArrow_mem_invertibleVertices (c : C _⦋0⦌) :
    (idArrow F).app _ c ∈ invertibleVertices F := by
  refine isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ c)) ?_ (isInvertibleEdge_id _)
  have e : lift (SSet.const ((idArrow F).app _ c)) (𝟙 Δ[1]) =
      lift (SSet.const c) (𝟙 Δ[1]) ≫ idArrow F ▷ Δ[1] := by
    rw [lift_whiskerRight, const_comp]
  rw [edge_component_homotopy, e, Category.assoc, ← homotopy_comp, Category.comp_id,
    homotopy_idArrow, lift_fst_assoc, const_comp]
  exact (SSet.yonedaEquiv_const_one _).symm

/-- A cocone in the arrows out of values whose sources and targets are colimit cocones is a
colimit cocone. -/
theorem isColimitCocone_of_base_π [Quasicategory C] (hF : PreservesColimitsOfShape K F)
    {h : K ⊗ Δ[1] ⟶ arrowsFrom F} {x : (arrowsFrom F) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hb : IsColimitCocone (h ≫ base F) ((base F).app _ x))
    (hp : IsColimitCocone (h ≫ π F) ((π F).app _ x)) : IsColimitCocone h x := by
  let b := Limits.pullback.snd F (arrowEnd D 0)
  have hsq : b ≫ arrowEnd D 0 = base F ≫ F := Limits.pullback.condition.symm
  have h₀ : IsColimitCocone ((h ≫ b) ≫ arrowEnd D 0) ((arrowEnd D 0).app _ (b.app _ x)) := by
    rw [Category.assoc, hsq, ← Category.assoc]
    exact (congrArg (fun φ : arrowsFrom F ⟶ D => φ.app _ x) hsq).symm ▸ hF _ _ hb
  have := (isIsofibration_arrowEnd_zero D).2.2.1
  refine IsColimitCocone.of_isPullback_innerFibration (IsPullback.of_hasPullback F (arrowEnd D 0))
    hx hb (isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const b hx) fun k => ?_) h₀
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
  rw [← arrowEnd_eq_evalAt]
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · exact h₀
  · rw [Category.assoc]
    exact hp

variable [Quasicategory C]

/-- The identity arrows of a functor preserve the colimits that it preserves. -/
theorem preservesColimitsOfShape_idArrow (hF : PreservesColimitsOfShape K F) :
    PreservesColimitsOfShape K (idArrow F) := fun h x hh => by
  refine isColimitCocone_of_base_π hF (ι₁_comp_comp_eq_const _ hh.1) ?_ ?_
  · rw [Category.assoc, idArrow_base, Category.comp_id]
    exact (congrArg (fun φ : C ⟶ C => φ.app _ x) idArrow_base).symm ▸ hh
  · rw [Category.assoc, idArrow_π]
    exact (congrArg (fun φ : C ⟶ D => φ.app _ x) idArrow_π).symm ▸ hF _ _ hh

/-- An invertible arrow receives an invertible edge from the identity arrow at its object. -/
theorem exists_invertibleEdge_idArrow {v : (arrowsFrom F) _⦋0⦌}
    (hv : v ∈ invertibleVertices F) :
    ∃ e : Edge ((idArrow F).app _ ((base F).app _ v)) v, IsInvertibleEdge e := by
  have hc : (base F).app _ ((idArrow F).app _ ((base F).app _ v)) = (base F).app _ v :=
    congrArg (fun φ : C ⟶ C => φ.app _ ((base F).app _ v)) idArrow_base
  obtain ⟨e, he⟩ := (isInitialOver_base_idArrow (F := F) ((base F).app _ v)).exists_edge_lift
    ((Edge.id ((base F).app _ v)).ofEq hc.symm rfl)
  have hb : IsInvertibleEdge (e.map (base F)) :=
    isInvertibleEdge_of_edge_eq (f := Edge.id _) he.symm (isInvertibleEdge_id _)
  refine ⟨e, isInvertibleEdge_of_base_π e hb ?_⟩
  obtain ⟨I₀⟩ := (hb.map F).nonempty_invStruct
  have := SSet.isIso_homMk_of_invStruct I₀
  obtain ⟨I₁⟩ := IsInvertibleEdge.nonempty_invStruct
    (idArrow_mem_invertibleVertices (F := F) ((base F).app _ v))
  have := SSet.isIso_homMk_of_invStruct I₁
  obtain ⟨I₂⟩ := IsInvertibleEdge.nonempty_invStruct hv
  have := SSet.isIso_homMk_of_invStruct I₂
  have sq := homMk_map_base_comp_arrowsFromEdge e
  have : IsIso (HomotopyCategory.homMk (e.map (π F)).toTruncated) := by
    rw [← IsIso.inv_hom_id_assoc (HomotopyCategory.homMk (arrowsFromEdge
      ((idArrow F).app _ ((base F).app _ v))).toTruncated)
      (HomotopyCategory.homMk (e.map (π F)).toTruncated), ← sq]
    infer_instance
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ this
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The invertible arrows out of the values of a cocontinuous functor are closed under small
colimits. -/
theorem isClosedUnderSmallColimits_invertibleVertices (hC : SSet.IsCocomplete.{w} C)
    (hD : SSet.IsCocomplete.{w} D) (hF : SSet.PreservesSmallColimits.{w} F)
    [Quasicategory (arrowsFrom F)] :
    IsClosedUnderSmallColimits.{w} (arrowsFrom F) (invertibleVertices F) := fun K hK p c hv hc => by
  have hF' := (preservesSmallColimits_iff F).1 hF K hK
  have hC' := hasColimitsOfShape_of_isCocomplete hC hK
  have hD' := hasColimitsOfShape_of_isCocomplete hD hK
  have hh := isColimitCocone_of_sset hc
  let H := homotopy (𝟙 (arrowsFrom F))
  have e₀ : ι₀ ≫ H = base F ≫ F := by rw [ι₀_homotopy, Category.id_comp]
  have e₁ : ι₁ ≫ H = π F := by rw [ι₁_homotopy, Category.id_comp]
  refine isInvertibleEdge_of_edge_eq ?_ (IsColimitCocone.isInvertibleEdge_component H hh.1 ?_ ?_
    fun k => ?_)
  · exact (edge_component_homotopy _).symm
  · rw [e₀, ← Category.assoc]
    exact hF' _ _ (preservesColimitsOfShape_base hF' hC' hD' _ _ hh)
  · rw [e₁]
    exact preservesColimitsOfShape_π hF' hC' hD' _ _ hh
  · refine isInvertibleEdge_of_edge_eq ?_ (hv k)
    rw [ι₀_coconeCylinder]
    exact edge_component_homotopy _

/-- **A map from a compact object to an invertible arrow factors through a compact invertible
arrow**, if the source has compact objects that detect invertible edges. -/
theorem exists_factor_invertibleVertices [Quasicategory (arrowsFrom F)] {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) (hC : SSet.IsCocomplete.{w} C) (hD : SSet.IsCocomplete.{w} D)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f)
    (hF : SSet.PreservesSmallColimits.{w} F) {G₀ : Set (C _⦋0⦌)} [Small.{w} G₀]
    (hG₀ : ∀ g ∈ G₀, SSet.IsCardinalCompact.{w} κ g) (hdet : DetectsInvertible G₀)
    {g : (arrowsFrom F) _⦋0⦌} (hg : SSet.IsCardinalCompact.{w} κ g)
    {q : (arrowsFrom F) _⦋0⦌} (hq : q ∈ invertibleVertices F)
    (f : HomotopyCategory.mk (V := (truncation 2).obj (arrowsFrom F)) g ⟶ HomotopyCategory.mk q) :
    ∃ a ∈ invertibleVertices F, SSet.IsCardinalCompact.{w} κ a ∧
      ∃ (α : HomotopyCategory.mk (V := (truncation 2).obj (arrowsFrom F)) g ⟶
          HomotopyCategory.mk a)
        (β : HomotopyCategory.mk (V := (truncation 2).obj (arrowsFrom F)) a ⟶
          HomotopyCategory.mk q), α ≫ β = f := by
  obtain ⟨G, -, -, hG, -, hgen⟩ := exists_filteredGenerators hC hloc hκ G₀ hG₀ hdet
  obtain ⟨K, hK, h, hfil, hh, hk⟩ := hgen ((base F).app _ q)
  have := hK
  have hh' := preservesColimitsOfShape_idArrow ((preservesSmallColimits_iff F).1 hF K hK) _ _ hh
  obtain ⟨c, hc, hcx⟩ := exists_coconeCylinder_eq (p := (ι₀ ≫ h) ≫ idArrow F) _ _
    (Category.assoc _ _ _).symm hh'.1
  obtain ⟨e, he⟩ := exists_invertibleEdge_idArrow hq
  obtain ⟨I⟩ := he.nonempty_invStruct
  have : IsIso (edgeClass e) := SSet.isIso_homMk_of_invStruct I
  obtain ⟨k₀⟩ := SSet.IsCardinalFiltered.nonempty_vertex hκ.aleph0_le hfil
  obtain ⟨k, α, hα⟩ := SSet.IsCardinalCompact.exists_coconeLeg_factor hg hfil
    (IsColimitCocone.sset (c := c) (by rw [hc, hcx]; exact hh')) k₀
    ((f ≫ inv (edgeClass e)) ≫ eqToHom (congrArg HomotopyCategory.mk hcx.symm))
  refine ⟨_, idArrow_mem_invertibleVertices _, ?_, α,
    edgeClass (coconeLeg c k) ≫ eqToHom (congrArg HomotopyCategory.mk hcx) ≫ edgeClass e, ?_⟩
  · refine (isInitialOver_base_idArrow _).isCardinalCompact
      (fun L hL p' c' _ hc' => (cocontinuous hC hD hF).2.1 L hL p' c' hc') ?_
    exact (congrArg (SSet.IsCardinalCompact.{w} κ)
      (congrArg (fun φ : C ⟶ C => φ.app _ ((ι₀ ≫ h).app _ k)) idArrow_base)).mpr (hG _ (hk k))
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hcx) ≫ edgeClass e) hα).trans ?_)
    simp

end InfinityCat.arrowsFrom
