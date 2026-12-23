import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.LocalCospanLoops

/-!
# The points that lead to the components of a section, by transport

A point of a fibre over a diagram on the nerve of a thin category leads to the components of a
section exactly when it is transported to them along the edges of the diagram.

## Main results

* `SSet.transports_of_mem_fibreComponents`, `SSet.mem_fibreComponents_of_transports`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat

noncomputable section

namespace SSet

variable {B : SSet.{u}} [Quasicategory B] {C : Type u} [SmallCategory C] [Quiver.IsThin C]
  {X : Over B} {d : nerve C ⟶ B} {σ : Over.mk d ⟶ X} {K : SSet.{u}} {i : K ⟶ nerve C}
  (hX : leftFibrations X.hom) {v : (nerve C) _⦋0⦌}
  {x : (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v))) _⦋0⦌}

include hX

/-- Points that lead to the components of a section are transported there. -/
theorem transports_of_mem_fibreComponents
    (h : x ∈ fibreComponents d i (alongDiagramSection d σ) v) (k : K _⦋0⦌)
    (a : Edge v (i.app _ k)) :
    Transports (edgeClass (a.map d)) x (yonedaEquiv (sectionPoint d σ (i.app _ k))) := by
  obtain ⟨t, ht, ε, hε⟩ := LeftClass.exists_edge_from hX (hom_app_fst x) (a.map d)
  obtain ⟨y, rfl⟩ := exists_fibre_point t ht
  have ext : ∀ {z z' : (pullback X.hom d) _⦋0⦌},
      (pullback.fst X.hom d).app _ z = (pullback.fst X.hom d).app _ z' →
      (pullback.snd X.hom d).app _ z = (pullback.snd X.hom d).app _ z' → z = z' := fun h₁ h₂ ↦
    yonedaEquiv.symm.injective (pullback.hom_ext
      ((yonedaEquiv_symm_comp _ _).trans ((congrArg _ h₁).trans (yonedaEquiv_symm_comp _ _).symm))
      ((yonedaEquiv_symm_comp _ _).trans ((congrArg _ h₂).trans (yonedaEquiv_symm_comp _ _).symm)))
  have hfst : ∀ (w : (nerve C) _⦋0⦌) (z : (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ w)))
      _⦋0⦌), (pullback.fst X.hom d).app _ ((fibreToAlong d X w).app _ z) =
        (pullback.fst _ _ : _ ⟶ X.left).app _ z := fun w z ↦ by
    change (fibreToAlong d X w ≫ pullback.fst X.hom d).app _ z = _
    rw [pullback.lift_fst]
  let q : Δ[1] ⟶ pullback X.hom d := pullback.lift (yonedaEquiv.symm ε.edge)
    (yonedaEquiv.symm a.edge) (by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hε]
      rfl)
  have hq₁ : (pullback.fst X.hom d).app _ (yonedaEquiv q) = ε.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hq₂ : (pullback.snd X.hom d).app _ (yonedaEquiv q) = a.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  let e : Edge ((fibreToAlong d X v).app _ x) ((fibreToAlong d X (i.app _ k)).app _ y) :=
    Edge.mk (yonedaEquiv q)
      (ext ((δ_naturality_apply _ _ _).trans ((congrArg _ hq₁).trans
          (ε.src_eq.trans (hfst v x).symm)))
        ((δ_naturality_apply _ _ _).trans ((congrArg _ hq₂).trans
          (a.src_eq.trans (hom_app_fibreToAlong d v x).symm))))
      (ext ((δ_naturality_apply _ _ _).trans ((congrArg _ hq₁).trans
          (ε.tgt_eq.trans (hfst _ y).symm)))
        ((δ_naturality_apply _ _ _).trans ((congrArg _ hq₂).trans
          (a.tgt_eq.trans (hom_app_fibreToAlong d _ y).symm))))
  obtain ⟨c⟩ := h _ k ⟨e⟩ (hom_app_fibreToAlong d _ y)
  have hσ : (pullback.fst X.hom d).app _ ((alongDiagramSection d σ).left.app _ (i.app _ k)) =
      (pullback.fst _ _ : _ ⟶ X.left).app _ (yonedaEquiv (sectionPoint d σ (i.app _ k))) := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, const_comp, yonedaEquiv_const]
    change ((alongDiagramSection d σ).left ≫ pullback.fst X.hom d).app _ _ = _
    rw [show (alongDiagramSection d σ).left ≫ pullback.fst X.hom d = σ.left from
      pullback.lift_fst _ _ _]
  have hc : (pullback.snd X.hom d).app _ c.edge = (Edge.id (i.app _ k)).edge :=
    edge_eq_of_isThin
      (((c.map (pullback.snd X.hom d)).src_eq.trans (hom_app_fibreToAlong d _ y)).trans
        (Edge.id _).src_eq.symm)
      (((c.map (pullback.snd X.hom d)).tgt_eq.trans
        (hom_app_section (σ := alongDiagramSection d σ) _)).trans (Edge.id _).tgt_eq.symm)
  have hc' : Transports (edgeClass (Edge.id (d.app _ (i.app _ k)))) y
      (yonedaEquiv (sectionPoint d σ (i.app _ k))) := by
    refine Transports.of_edge _ ((c.map (pullback.fst X.hom d)).ofEq (hfst _ y) hσ) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := X.hom)
      (g := d)) (op ⦋1⦌)) c.edge :).trans ?_
    refine (congrArg (d.app _) hc).trans ?_
    exact (σ_naturality_apply d 0 _)
  have := (Transports.of_edge (a.map d) ε hε).trans hX hc'
  exact (congrArg (fun m ↦ Transports m x _) ((congrArg (_ ≫ ·)
    (SSet.Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))).mp this

/-- A point transported to the components of a section over vertices that lead to all those of the
image leads to them. -/
theorem mem_fibreComponents_of_transports
    (h : ∀ k : K _⦋0⦌, ∃ k₀ : K _⦋0⦌, Nonempty (Edge (i.app _ k₀) (i.app _ k)) ∧
      ∃ a : Edge v (i.app _ k₀),
        Transports (edgeClass (a.map d)) x (yonedaEquiv (sectionPoint d σ (i.app _ k₀)))) :
    x ∈ fibreComponents d i (alongDiagramSection d σ) v := by
  refine mem_fibreComponents_of_edges hX fun k ↦ ?_
  obtain ⟨k₀, hk, a, ha⟩ := h k
  obtain ⟨δ, hδ⟩ := (transports_id_self x).div hX ha (a.map d) (Category.id_comp _)
  exact ⟨k₀, hk, a, δ.ofEq rfl (by
    rw [← yonedaEquiv_comp, pullback.lift_fst, const_comp, yonedaEquiv_const]), hδ⟩

end SSet

end
