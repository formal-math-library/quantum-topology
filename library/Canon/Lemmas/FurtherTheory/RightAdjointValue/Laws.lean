import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.Descent.TerminalArrows
import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.TerminalOverEquivalence
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Uniqueness, invariance and composition of values of right adjoints

In quasicategories two values at one object are joined by an invertible edge and the terminal
objects over it form a contractible space, an object with an invertible edge from a value is a
value, and values of values are values of the composite (Cisinski, *Higher categories and
homotopical algebra*, 6.1.7, 6.1.8 and 6.1.9, at one object).

## Main results

* `FurtherTheory.RightAdjointValue.exists_isInvertibleEdge`
* `FurtherTheory.RightAdjointValue.trivialFibrations_toUnit_values`
* `FurtherTheory.RightAdjointValue.of_isInvertibleEdge`
* `FurtherTheory.RightAdjointValue.comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace FurtherTheory.RightAdjointValue

variable {A B C D : SSet.{u}} [Quasicategory B] [Quasicategory C] [Quasicategory D] {F : C ⟶ D}
  {d : D _⦋0⦌}

/-- Two values at one object of a right adjoint are joined by an invertible edge. -/
theorem exists_isInvertibleEdge {c c' : C _⦋0⦌} (h : IsRightAdjointValueAt F d c)
    (h' : IsRightAdjointValueAt F d c') : ∃ e : Edge c c', IsInvertibleEdge e := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := h'
  have := quasicategory_overObjects F d
  have hv' := (isStronglyFinal_iff_isHomTerminal v).2 hv
  have hw' := (isStronglyFinal_iff_isHomTerminal w).2 hw
  obtain ⟨e⟩ := hw'.nonempty_edge v
  exact ⟨e.map _, (hv'.isInvertibleEdge hw' e).map _⟩

/-- The terminal objects over `d` form a contractible space as soon as there is one. -/
theorem trivialFibrations_toUnit_values {c : C _⦋0⦌} (h : IsRightAdjointValueAt F d c) :
    trivialFibrations (toUnit
      (SSet.fullSubcomplex (overObjects F d) (SSet.IsHomTerminal (overObjects F d))
          : SSet.{u})) := by
  obtain ⟨v, hv, -⟩ := h
  have := quasicategory_overObjects F d
  rw [trivialFibrations_toUnit_iff_boundary]
  rintro (_ | n) s
  · have : ∀ m, IsEmpty ((∂Δ[0] : SSet.{u}).obj m) := fun m => ⟨fun x => x.2 fun i =>
      ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
    exact ⟨SSet.yonedaEquiv.symm ⟨v, (vertex_mem_fullSubcomplex_iff_pred _ v).2 hv⟩,
      SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => (this m).elim x⟩
  · let P := SSet.fullSubcomplex (overObjects F d) (SSet.IsHomTerminal (overObjects F d))
    have hlast : IsStronglyFinal
        ((s ≫ P.ι).app _ (boundaryVertex n (Fin.last (n + 1)))) :=
      (isStronglyFinal_iff_isHomTerminal _).2 ((vertex_mem_fullSubcomplex_iff_pred _ _).1
        (s.app _ (boundaryVertex n (Fin.last (n + 1)))).2)
    obtain ⟨τ, hτ⟩ := hlast n (s ≫ P.ι) rfl
    have hmem : Subfunctor.range τ ≤ P := by
      rintro k _ ⟨x, rfl⟩ f
      rw [← NatTrans.naturality_apply τ f.op x]
      have hx : (Δ[n + 1] : SSet.{u}).map f.op x ∈
          (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        exact Set.mem_univ _
      refine Eq.mpr (congrArg (SSet.IsHomTerminal _) (ConcreteCategory.congr_hom
        (NatTrans.congr_app hτ (op ⦋0⦌)) ⟨_, hx⟩)) ?_
      exact (vertex_mem_fullSubcomplex_iff_pred _ _).1 (s.app _ ⟨_, hx⟩).2
    exact ⟨Subcomplex.lift τ hmem, (cancel_mono P.ι).1
      (by rw [Category.assoc, Subcomplex.lift_ι, hτ])⟩

/-- An object with an invertible edge from a value of a right adjoint is a value. -/
theorem of_isInvertibleEdge {c c' : C _⦋0⦌} (h : IsRightAdjointValueAt F d c) {e : Edge c c'}
    (he : IsInvertibleEdge e) : IsRightAdjointValueAt F d c' := by
  obtain ⟨v, hv, hvc⟩ := h
  have := quasicategory_overObjects F d
  have hv' := (isStronglyFinal_iff_isHomTerminal v).2 hv
  obtain ⟨a, δ, ha, -, rfl⟩ := overObjects.exists_pointOfEdge_eq v
  obtain rfl : a = c := ha.symm.trans hvc
  have : IsIso (HomotopyCategory.homMk (e.map F).toTruncated) :=
    (isInvertibleEdge_iff_isIso_class _).1 (he.map F)
  obtain ⟨δ', hδ'⟩ := TwoCells.exists_homMk_eq
    (inv (HomotopyCategory.homMk (e.map F).toTruncated) ≫ HomotopyCategory.homMk δ.toTruncated)
  obtain ⟨k, hk⟩ := overObjects.exists_edge_of_homMk_comp_eq (F := F) (δ := δ) (ε := δ') e
    (by rw [hδ', IsIso.hom_inv_id_assoc])
  have hinv : IsInvertibleEdge k := overObjects.isConservative_base F d k
    (isInvertibleEdge_of_edge_eq (f := e) (f' := k.map (overObjects.base F d)) hk.symm he)
  exact ⟨_, (isStronglyFinal_iff_isHomTerminal _).1
    (isStronglyFinal_of_isInvertibleEdge hv' hinv), overObjects.base_app_pointOfEdge δ'⟩

/-- **Values of values are values of the composite.** -/
theorem comp [Quasicategory A] {f : A ⟶ B} {p : B ⟶ D} {e : B _⦋0⦌} {c : A _⦋0⦌}
    (hc : IsRightAdjointValueAt f e c) (he : IsRightAdjointValueAt p d e) :
    IsRightAdjointValueAt (f ≫ p) d c := by
  obtain ⟨v, hv, hve⟩ := he
  obtain ⟨w, hw, hwc⟩ := hc
  have := quasicategory_overObjects p d
  have := quasicategory_overObjects (f ≫ p) d
  have := quasicategory_overObjects f e
  obtain ⟨b, ε, hb, -, rfl⟩ := overObjects.exists_pointOfEdge_eq v
  obtain rfl : b = e := hb.symm.trans hve
  obtain ⟨a, δ, ha, -, rfl⟩ := overObjects.exists_pointOfEdge_eq w
  obtain rfl : a = c := ha.symm.trans hwc
  have hv' := (isStronglyFinal_iff_isHomTerminal _).2 hv
  have hw' := (isStronglyFinal_iff_isHomTerminal _).2 hw
  -- the composite arrow
  obtain ⟨ε', hε'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (δ.map p).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated)
  let ε₁ : Edge ((f ≫ p).app _ _) d := ε'
  refine ⟨SSet.yonedaEquiv (overObjects.pointOfEdge (F := f ≫ p) ε₁),
    (isStronglyFinal_iff_isHomTerminal _).1 fun n σ hσ => ?_,
    overObjects.base_app_pointOfEdge _⟩
  let Z : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let L : Z _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let Φ : overObjects (f ≫ p) d ⟶ overObjects p d :=
    overObjects.mk (overObjects.base (f ≫ p) d ≫ f) (overObjects.homotopy (𝟙 _))
      (by rw [overObjects.ι₀_homotopy, Category.id_comp, Category.assoc])
      (overObjects.ι₁_homotopy _)
  have hΦb : Φ ≫ overObjects.base p d = overObjects.base (f ≫ p) d ≫ f :=
    overObjects.mk_base _ _ _ _
  have hΦh : ∀ {W : SSet.{u}} (g : W ⟶ overObjects (f ≫ p) d),
      overObjects.homotopy (g ≫ Φ) = overObjects.homotopy g := fun g => by
    rw [overObjects.homotopy_comp, overObjects.homotopy_mk, ← overObjects.homotopy_comp,
      Category.comp_id]
  have hΦpt : overObjects.pointOfEdge ε₁ ≫ Φ = overObjects.pointOfEdge ε' := by
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, hΦb, ← Category.assoc, overObjects.pointOfEdge_base,
        overObjects.pointOfEdge_base, SSet.yonedaEquiv_symm_comp]
    · rw [hΦh, overObjects.homotopy_pointOfEdge, overObjects.homotopy_pointOfEdge]
      rfl
  have hlast : (SSet.yonedaEquiv.symm L : Δ[0] ⟶ Z) ≫ σ = overObjects.pointOfEdge ε₁ := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact (congrArg SSet.yonedaEquiv.symm hσ).trans (Equiv.symm_apply_apply _ _)
  -- contract the image of the boundary onto the value of the right adjoint of `p`
  obtain ⟨l, hl₀, hl₁⟩ := exists_homotopy_const_of_isStronglyFinal hv'
  let G : Z ⊗ Δ[1] ⟶ overObjects p d := (σ ≫ Φ) ▷ Δ[1] ≫ l
  have hG₀ : ι₀ ≫ G = σ ≫ Φ := by rw [ι₀_comp_assoc, hl₀, Category.comp_id]
  have hG₁ : ι₁ ≫ G = SSet.const (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) := by
    rw [ι₁_comp_assoc, hl₁, comp_const]
  let τ : Z ⟶ overObjects f b :=
    overObjects.mk (σ ≫ overObjects.base (f ≫ p) d) (G ≫ overObjects.base p d)
      (by rw [← Category.assoc, hG₀, Category.assoc, hΦb, Category.assoc])
      (by rw [← Category.assoc, hG₁, const_comp, overObjects.base_app_pointOfEdge])
  have hτlast : IsStronglyFinal (τ.app _ L) := by
    obtain ⟨a', δ', ha', hedge, hpt⟩ := overObjects.exists_pointOfEdge_eq (τ.app _ L)
    obtain rfl : a' = a := by
      have h1 : (τ ≫ overObjects.base f _).app _ L = a' := ha'
      rw [overObjects.mk_base] at h1
      refine h1.symm.trans ?_
      rw [NatTrans.comp_app_apply, hσ]
      exact overObjects.base_app_pointOfEdge ε₁
    let g := (MapEdge.component l hl₀ hl₁
      (SSet.yonedaEquiv (overObjects.pointOfEdge ε'))).ofEq
        rfl (InitialVertex.const_app_zero _ _)
    let g' : Edge _ _ := ((g.map (overObjects.base p d)).ofEq
      (overObjects.base_app_pointOfEdge ε') (overObjects.base_app_pointOfEdge ε))
    have hg : HomotopyCategory.homMk (g'.map p).toTruncated ≫
        HomotopyCategory.homMk ε.toTruncated = HomotopyCategory.homMk ε'.toTruncated :=
      overObjects.homMk_comp_homMk_of_edge_pointOfEdge g
    obtain rfl : δ' = g' := by
      refine Edge.ext (hedge.trans ?_)
      change _ = (overObjects.base p d).app _ (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp]
      refine congrArg SSet.yonedaEquiv ?_
      refine (congrArg (fun z => _ ≫ overObjects.homotopy z)
        (SSet.yonedaEquiv_symm_comp L τ).symm).trans ?_
      rw [overObjects.homotopy_comp (SSet.yonedaEquiv.symm L), overObjects.homotopy_mk,
        Category.assoc]
      change _ ≫ _ ▷ Δ[1] ≫ (σ ≫ Φ) ▷ Δ[1] ≫ l ≫ _ = _
      rw [← comp_whiskerRight_assoc, ← Category.assoc (SSet.yonedaEquiv.symm L), hlast, hΦpt,
        lift_whiskerRight_assoc, const_comp, Category.assoc]
      refine congrArg (fun z => lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ _) ?_
      exact congrArg ((overObjects.pointOfEdge ε').app (op ⦋0⦌))
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    have hδ : HomotopyCategory.homMk δ.toTruncated = HomotopyCategory.homMk g'.toTruncated := by
      refine (overObjects.bijective_map_comp_of_isStronglyFinal (F := p) hv' _).1 ?_
      exact (congrArg (· ≫ HomotopyCategory.homMk ε.toTruncated)
          (Truncated.mapHomotopyCategory_homMk _ _)).trans
        ((hε'.symm.trans hg.symm).trans (congrArg (· ≫ HomotopyCategory.homMk ε.toTruncated)
          (Truncated.mapHomotopyCategory_homMk _ _).symm))
    obtain ⟨k, hk⟩ := overObjects.exists_edge_of_homMk_comp_eq (F := f) (δ := δ) (ε := g')
      (Edge.id _) (by
        rw [show (Edge.id _).map f = Edge.id _ from Edge.ext (σ_naturality_apply f 0 _),
          hδ]
        exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
    rw [← hpt]
    exact isStronglyFinal_of_isInvertibleEdge hw' (overObjects.isConservative_base f _ k
      (isInvertibleEdge_of_edge_eq (f := Edge.id _) (f' := k.map _) hk.symm
        (isInvertibleEdge_id _)))
  -- fill in the source, then lift the homotopy backwards from the value
  obtain ⟨τ', hτ'⟩ := hτlast n τ rfl
  let S := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  obtain ⟨H, hHS, -, hH⟩ := overObjects.liftsHomotopiesFromOne_base p d S
    (overObjects.homotopy τ') G (SSet.const (SSet.yonedaEquiv (overObjects.pointOfEdge ε)))
    (by rw [← overObjects.homotopy_comp, hτ', overObjects.homotopy_mk])
    (by rw [const_comp, overObjects.ι₁_homotopy, overObjects.base_app_pointOfEdge])
    (by rw [hG₁, comp_const])
  refine ⟨overObjects.mk (τ' ≫ overObjects.base f _) (overObjects.homotopy (ι₀ ≫ H)) ?_ ?_,
    overObjects.hom_ext ?_ ?_⟩
  · rw [overObjects.ι₀_homotopy, Category.assoc ι₀, hH, overObjects.ι₀_homotopy, Category.assoc,
      Category.assoc]
  · exact overObjects.ι₁_homotopy _
  · rw [Category.assoc, overObjects.mk_base, ← Category.assoc, hτ', overObjects.mk_base]
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, ← overObjects.homotopy_comp,
      ← Category.assoc, ← ι₀_comp, Category.assoc, hHS, hG₀, hΦh]

end FurtherTheory.RightAdjointValue
