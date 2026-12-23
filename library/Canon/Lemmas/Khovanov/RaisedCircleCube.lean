import Canon.Topology.Knot.Khovanov.Basic
import Canon.Lemmas.Khovanov.RaisedCircle

/-!
# The cube of the circle without crossings

The one resolution of the crossingless circle is the circle itself, and every Khovanov cube of it
has one circle at its one vertex.
-/

namespace Khovanov

open Set
open scoped TensorProduct DirectSum

open PlaneDiagram in
/-- The circle with no crossing has a cube of smoothings, with one circle at its one vertex. -/
theorem exists_resolutionCube_raisedCircle : ∃ Q : raisedCircle.ResolutionCube,
    ∀ J, Q.res J = raisedCircle.image ∧ Subsingleton (ConnectedComponents (Q.res J)) := by
  have hc : raisedCircle.crossings = ∅ := Set.eq_empty_iff_forall_notMem.2
    fun _ ⟨_, _, _, _, hs, ht, hne⟩ => hne (Prod.ext (hs.trans ht.symm) rfl)
  have hf : ∀ x : raisedCircle.crossingFinset, False := fun x => by
    have := (Set.Finite.mem_toFinset _).1 x.2
    rw [hc] at this; exact this
  have hs : Subsingleton (ConnectedComponents raisedCircle.image) := by
    have h : IsConnected raisedCircle.image := by
      have e : raisedCircle.image = range fun t => (raisedCircle.toFun (0 : Fin 1) t).1 :=
        Set.ext fun p => ⟨fun hp => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hp
          obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact hi, fun hp => mem_iUnion.2 ⟨(0 : Fin 1), hp⟩⟩
      rw [e]
      exact isConnected_range (raisedCircle.smooth (0 : Fin 1)).continuous.fst
    have := Subtype.preconnectedSpace h.isPreconnected
    infer_instance
  exact ⟨{ disc := fun _ => ∅
           res := fun _ => raisedCircle.image
           pairwiseDisjoint := by simp [hc]
           isResolution := fun J => ⟨fun p hp => by
              simp only [oneResolved, Finset.coe_map, mem_image] at hp
              obtain ⟨x, -⟩ := hp; exact (hf x).elim,
             fun _ => ∅, by simp [hc], rfl, by simp [hc]⟩
           isSmoothingAt := fun _ x => (hf x).elim
           eq_off := fun _ x => (hf x).elim
           eq_image_off := fun _ => rfl
           finite := fun _ => inferInstance }, fun _ => ⟨rfl, hs⟩⟩

open PlaneDiagram in
/-- The circle with no crossing has a Khovanov cube over every ring. -/
theorem nonempty_khovanovCube_raisedCircle (R : Type) [CommRing R] :
    Nonempty (raisedCircle.KhovanovCube R) := by
  obtain ⟨Q, -⟩ := exists_resolutionCube_raisedCircle
  have hf : ∀ x : raisedCircle.crossingFinset, False := fun x => by
    obtain ⟨_, _, _, _, hs, ht, hne⟩ := (Set.Finite.mem_toFinset _).1 x.2
    exact hne (Prod.ext (hs.trans ht.symm) rfl)
  exact ⟨⟨Q, fun _ x => (hf x).elim, fun _ x => (hf x).elim,
    ⟨fun _ x => (hf x).elim, fun _ _ => 1, fun o i => by
      have h : differential R (res := Q.res) (fun _ x => (hf x).elim) (fun _ _ => 1) o i = 0 :=
        DirectSum.linearMap_ext R fun J => LinearMap.ext fun v => by
          simp only [differential, LinearMap.comp_apply, DirectSum.toModule_lof,
            LinearMap.zero_apply]
          rw [Finset.sum_eq_zero fun x _ => (hf x).elim]; rfl
      rw [h, LinearMap.comp_zero]⟩⟩⟩

open PlaneDiagram in
/-- In every cube of the circle without crossings each vertex has one circle. -/
theorem card_components_raisedCircle (Q : raisedCircle.ResolutionCube)
    (J : raisedCircle.crossingFinset → Bool) :
    Fintype.card (ConnectedComponents (Q.res J)) = 1 := by
  have hc : raisedCircle.crossings = ∅ := Set.eq_empty_iff_forall_notMem.2
    fun _ ⟨_, _, _, _, hs, ht, hne⟩ => hne (Prod.ext (hs.trans ht.symm) rfl)
  have e : Q.res J = raisedCircle.image := by simpa [hc] using Q.eq_image_off J
  obtain ⟨Q', hQ⟩ := exists_resolutionCube_raisedCircle
  have : Subsingleton (ConnectedComponents (Q.res J)) := by
    rw [e, ← (hQ J).1]; exact (hQ J).2
  exact Fintype.card_eq_one_iff.2 ⟨ConnectedComponents.mk ⟨(raisedCircle.toFun (0 : Fin 1) 0).1,
    e ▸ Set.mem_iUnion.2 ⟨(0 : Fin 1), 0, rfl⟩⟩, fun c => Subsingleton.elim _ _⟩

end Khovanov
