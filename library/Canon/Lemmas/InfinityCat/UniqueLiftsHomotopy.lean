import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Filtered.DiscreteColimit
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths

/-!
# Homotopies in discrete left fibrations

A homotopy in a map with unique lifts from the first vertex that lies over a constant homotopy
is constant.  So maps over the base out of a simplicial set with a strongly initial vertex are
determined by its image, and the vertical paths are the points.

## Main results

* `InfinityCat.IsDiscreteLeftFibration.of_isPullback`: base change.
* `InfinityCat.IsDiscreteLeftFibration.eq_fst_comp_of_homotopy`: homotopies are constant.
* `InfinityCat.IsDiscreteLeftFibration.hom_ext_of_isStronglyInitial`: uniqueness of maps.
* `InfinityCat.IsDiscreteLeftFibration.isIso_source`: vertical paths are constant.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

noncomputable section

namespace InfinityCat.IsDiscreteLeftFibration

variable {K X S : SSet.{u}} {p : X ⟶ S} (hp : IsDiscreteLeftFibration p)

include hp

/-- The property is inherited by base changes. -/
theorem of_isPullback {Y T : SSet.{u}} {g : Y ⟶ X} {q : Y ⟶ T} {r : T ⟶ S}
    (sq : IsPullback g q p r) : IsDiscreteLeftFibration q := by
  have h : ∀ d, IsPullback (g.app d) (q.app d) (p.app d) (r.app d) := fun d =>
    sq.map ((CategoryTheory.evaluation _ _).obj d)
  simp only [Types.isPullback_iff] at h
  intro n τ y hy
  have w := fun d (z : Y.obj d) => ConcreteCategory.congr_hom (h d).1 z
  obtain ⟨s, ⟨hs, hs₀⟩, huniq⟩ := hp n (r.app _ τ) (g.app _ y) (by
    rw [vertexOf_app, ← hy]
    exact w _ y)
  obtain ⟨z, hz₁, hz₂⟩ := (h (op ⦋n⦌)).2.2 s τ hs
  refine ⟨z, ⟨hz₂, (h (op ⦋0⦌)).2.1 _ _ ⟨?_, ?_⟩⟩, fun z' hz' => ?_⟩
  · rw [← vertexOf_app, hz₁, hs₀]
  · rw [← vertexOf_app, hz₂, hy]
  · refine (h (op ⦋n⦌)).2.1 _ _ ⟨?_, hz'.1.trans hz₂.symm⟩
    rw [hz₁]
    exact huniq _ ⟨(w _ z').trans (congrArg (r.app _) hz'.1), by rw [vertexOf_app, hz'.2]⟩

/-- A homotopy over a constant one is constant. -/
theorem eq_fst_comp_of_homotopy {b : K ⟶ S} (H : K ⊗ Δ[1] ⟶ X)
    (hH : H ≫ p = fst _ _ ≫ b) : H = fst _ _ ≫ SSet.ι₀ ≫ H := by
  refine hp.hom_ext (by rw [hH, Category.assoc, Category.assoc, hH, SSet.ι₀_fst_assoc])
    fun v => ?_
  let E := homotopyEdge H v.1
  have hE : p.app _ E.edge =
      S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (b.app _ v.1) := by
    change (H ≫ p).app _ _ = _
    rw [hH]
    change b.app _ (K.σ 0 v.1) = _
    rw [SSet.σ_naturality_apply]
    exact congrArg (fun φ => S.map φ (b.app _ v.1)) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))
  have h₁ : vertexOf E.edge (1 : Fin 2) = X.δ 0 E.edge :=
    congrArg (fun φ => X.map φ E.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))
  have h := hp.end_eq_start hE
  rw [h₁, vertexOf_zero_one, E.tgt_eq, E.src_eq] at h
  rw [NatTrans.comp_app_apply]
  obtain hv | hv := prod_stdSimplex_one_vertex v
  · exact (congrArg (H.app _) hv).trans rfl
  · exact (congrArg (H.app _) hv).trans h

/-- Maps over the base that agree at a strongly initial vertex are equal. -/
theorem hom_ext_of_isStronglyInitial {b : K _⦋0⦌} (hb : IsStronglyInitial b) {f g : K ⟶ X}
    (hfg : f ≫ p = g ≫ p) (h : f.app _ b = g.app _ b) : f = g := by
  obtain ⟨H, h₀, h₁, hH⟩ := hp.leftFibrations.exists_homotopy_of_isStronglyInitial hb f g hfg h
  rw [← h₀, ← h₁]
  conv_rhs => rw [hp.eq_fst_comp_of_homotopy H hH, SSet.ι₁_fst_assoc]

/-- The vertical paths of a discrete left fibration are constant. -/
theorem isIso_source : IsIso (SSet.VerticalPath.source p) := by
  refine ⟨SSet.VerticalPath.refl p, SSet.VerticalPath.hom_ext _ ?_,
    SSet.VerticalPath.refl_source p⟩
  rw [comp_whiskerRight_assoc, SSet.VerticalPath.refl, SSet.VerticalPath.whiskerRight_curry_ev,
    id_whiskerRight, Category.id_comp, whiskerRight_fst, SSet.VerticalPath.source]
  exact (hp.eq_fst_comp_of_homotopy _ (SSet.VerticalPath.ev_comp p)).symm

end InfinityCat.IsDiscreteLeftFibration

end
