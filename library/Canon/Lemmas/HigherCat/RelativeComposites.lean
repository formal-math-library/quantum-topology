import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalSpace
import Canon.Lemmas.HigherCat.ClosedCellsStrict
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.FibreComponentsTransport
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HoPullbackLift

/-!
# Composites relative to the objects

In a Segal space a composable pair is determined by its two arrows, up to a path. The path may be
chosen constant at the objects of the pair.

## Main results

* `HigherCat.exists_edge_over_of_isWeakEquivalence`: points that become equal under an equivalence
  over a base are joined by an edge over a degenerate edge.
* `HigherCat.IsSegalSpace.exists_edge_over`: the composites in a Segal space.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

/-- Two points of a Kan complex that become equal under a weak homotopy equivalence `q` over a base
are joined by an edge over the degenerate edge, after any map into a Kan fibration over the base. -/
theorem exists_edge_over_of_isWeakEquivalence {M E N Q N' : SSet.{u}} [SSet.KanComplex M]
    [SSet.KanComplex E] [SSet.KanComplex N] [SSet.KanComplex Q] [SSet.KanComplex N']
    (i : M ⟶ E) (p : E ⟶ N) [Fibration p] {q : M ⟶ Q} (hq : IsWeakEquivalence q) {v : N ⟶ N'}
    (hv : IsWeakEquivalence v) {p' : Q ⟶ N'} (w : (i ≫ p) ≫ v = q ≫ p') {x y : M _⦋0⦌}
    (hxy : q.app _ x = q.app _ y) (h : (i ≫ p).app _ x = (i ≫ p).app _ y) :
    ∃ c : E _⦋1⦌, E.δ 1 c = i.app _ x ∧ E.δ 0 c = i.app _ y ∧
      p.app _ c = N.σ 0 (p.app _ (i.app _ x)) := by
  have := kanComplex_stdSimplex_zero.{u}
  let z : N _⦋0⦌ := (i ≫ p).app _ x
  let b : (Δ[0] : SSet.{u}) ⟶ N := SSet.const z
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hb : b.app (op ⦋0⦌) o = z := const_app_vertex z o
  have hx : (i ≫ p).app (op ⦋0⦌) x = b.app (op ⦋0⦌) o := hb.symm
  have hy : (i ≫ p).app (op ⦋0⦌) y = b.app (op ⦋0⦌) o := h.symm.trans hx
  -- the two points agree in the homotopy fibre of `i ≫ p`
  have e₁ : SSet.π₀.mk (hoPullback.vertex x o hx) = SSet.π₀.mk (hoPullback.vertex y o hy) := by
    have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hq
      (isWeakEquivalence_id (Δ[0] : SSet.{u})) hv w
      (show b ≫ v = 𝟙 _ ≫ b ≫ v from (Category.id_comp _).symm)
    refine hm.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    have hx' : p'.app (op ⦋0⦌) (q.app _ x) = (b ≫ v).app (op ⦋0⦌) o :=
      (congrArg (fun t => t.app (op ⦋0⦌) x) w).symm.trans (congrArg (v.app (op ⦋0⦌)) hx)
    rw [hoPullback.map_app_vertex q (𝟙 _) v w _ x o hx rfl rfl hx',
      hoPullback.map_app_vertex q (𝟙 _) v w _ y o hy hxy.symm rfl hx']
  -- hence in that of `p`
  have e₂ : SSet.π₀.mk (hoPullback.vertex (f := p) (g := b) (i.app _ x) o hx) =
      SSet.π₀.mk (hoPullback.vertex (f := p) (g := b) (i.app _ y) o hy) := by
    have e := congrArg (SSet.mapπ₀ (hoPullback.map (f := i ≫ p) (g := b) (f' := p) (g' := b) i
      (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))) e₁
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    rwa [hoPullback.map_app_vertex i (𝟙 _) (𝟙 _) _ _ x o hx rfl rfl hx,
      hoPullback.map_app_vertex i (𝟙 _) (𝟙 _) _ _ y o hy rfl rfl hy] at e
  -- hence in its fibre
  have hP := IsPullback.of_hasPullback p b
  have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst hP
  have hlift : ∀ a : E _⦋0⦌, p.app _ a = z → ∃ a' : (pullback p b) _⦋0⦌,
      (pullback.fst p b).app _ a' = a ∧ (pullback.snd p b).app _ a' = o := fun a ha => by
    have w' : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ E) ≫ p = 𝟙 _ ≫ b := by
      rw [SSet.const_comp, ha, Category.id_comp]
    refine ⟨(pullback.lift _ _ w').app _ o, ?_, ?_⟩
    · exact (congrArg (fun t => t.app (op ⦋0⦌) o) (pullback.lift_fst _ _ w')).trans
        (const_app_vertex a o)
    · exact congrArg (fun t => t.app (op ⦋0⦌) o) (pullback.lift_snd _ _ w')
  obtain ⟨x', hx', hx''⟩ := hlift _ rfl
  obtain ⟨y', hy', hy''⟩ := hlift _ h.symm
  have e₃ : SSet.π₀.mk x' = SSet.π₀.mk y' := by
    refine hl.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hoPullback.lift_app_eq_vertex hP.w x' hx' hx'' hx,
      hoPullback.lift_app_eq_vertex hP.w y' hy' hy'' hy]
    exact e₂
  obtain ⟨c, h₁, h₀, hc⟩ := exists_edge_over_of_π₀_mk_eq p (x := b) e₃
  exact ⟨c, h₁.trans hx', h₀.trans hy', hc.trans (congrArg _ (SSet.yonedaEquiv_const _))⟩

/-- **Composites are unique over the objects.** Let `g` be a map of Segal spaces, whose map between
the spaces of composable pairs factors through a Kan fibration `p`. Two composable pairs with the
same arrows, and with the same image under `g`, are joined by an edge over the degenerate edge. -/
theorem IsSegalSpace.exists_edge_over {M N : SimplicialObject SSet.{u}} (hM : IsSegalSpace M)
    (hN : IsSegalSpace N) (g : M ⟶ N) {E : SSet.{u}} [SSet.KanComplex E] (i : M _⦋2⦌ ⟶ E)
    {p : E ⟶ N _⦋2⦌} (hp : Fibration p) (w : i ≫ p = g.app _) {x y : (M _⦋2⦌) _⦋0⦌}
    (h₂ : (M.δ (2 : Fin 3)).app _ x = (M.δ (2 : Fin 3)).app _ y)
    (h₀ : (M.δ (0 : Fin 3)).app _ x = (M.δ (0 : Fin 3)).app _ y)
    (h : (g.app _).app _ x = (g.app _).app _ y) :
    ∃ c : E _⦋1⦌, E.δ 1 c = i.app _ x ∧ E.δ 0 c = i.app _ y ∧
      p.app _ c = SimplicialObject.σ (N _⦋2⦌) 0 (p.app _ (i.app _ x)) := by
  have kM := hM.1
  have kN := hN.1
  have := kM 0
  have := kM 1
  have := kM 2
  have := kN 0
  have := kN 1
  have := kN 2
  have sM := FurtherTheory.FusionLoops.HigherCat.IsSegalSpace.isHomotopyPullback_δ hM
  have sN := FurtherTheory.FusionLoops.HigherCat.IsSegalSpace.isHomotopyPullback_δ hN
  have := kanComplex_hoPullback (M.δ (0 : Fin 2)) (M.δ (1 : Fin 2))
  have := kanComplex_hoPullback (N.δ (0 : Fin 2)) (N.δ (1 : Fin 2))
  have hg (j : Fin 2) : M.δ j ≫ g.app (op ⦋0⦌) = g.app (op ⦋1⦌) ≫ N.δ j := g.naturality _
  let p' := hoPullback.map (g.app _) (g.app _) (g.app _) (hg 0) (hg 1)
  refine exists_edge_over_of_isWeakEquivalence i p sM.isWeakEquivalence_lift
    sN.isWeakEquivalence_lift (p' := p') ?_ ?_ ?_
  · rw [w, hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (g.naturality _).symm (g.naturality _).symm
  · have hw (z : (M _⦋2⦌) _⦋0⦌) := congrArg (fun t => t.app (op ⦋0⦌) z) sM.w
    rw [hoPullback.lift_app_eq_vertex _ x rfl rfl (hw x),
      hoPullback.lift_app_eq_vertex _ y rfl rfl (hw y)]
    exact hoPullback.vertex_congr _ h₂ h₀
  · rw [w]
    exact h

end HigherCat
