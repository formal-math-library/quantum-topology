/-
A curve that is put together along a graph with new numbers.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Assembly
import Canon.Lemmas.GromovWitten.CurveGraph.Renumber
import Canon.Lemmas.GromovWitten.CurveGraph.TurnRound
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# New numbers for the parts of a curve

A curve that is put together along a graph is put together along the graph with other vertices and
edges, too, and some of the spheres can be turned round.

## Main results

* `GromovWitten.CurveGraph.IsRenumbering.isJoined`
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (endPoint)

variable {V E V' E' : Type} [DecidableEq V] [DecidableEq V'] {n : ℕ} {Γ : CurveGraph V E n}
  {Γ' : CurveGraph V' E' n} {ρ : Renumbering V E V' E'}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)}
  {C' : ∀ v, StableNodalCurve (Γ'.genus v) (Γ'.numPoints v)} {D : NodalCurve n}
  {i : ∀ v, (C' v).carrier → D.carrier} {j : E' → OnePoint ℂ → D.carrier}

/-- **A curve that is put together along a graph** is put together along the graph with other
vertices and edges, too. -/
theorem IsRenumbering.isJoined (hρ : IsRenumbering ρ Γ Γ') (hA : Γ'.IsJoined C' D i j)
    {φ : ∀ v, (C v).carrier → (C' (ρ.vertex v)).carrier}
    (hφ : ∀ v, ¬ Γ.IsPoint v →
      ∃ e : RiemannSurface.Biholomorph (C v).carrier (C' (ρ.vertex v)).carrier,
        Sym2.map e.toEquiv '' (C v).nodePairs = (C' (ρ.vertex v)).nodePairs ∧
        (∀ x, (C' (ρ.vertex v)).mark (hρ.label v x) = e.toEquiv ((C v).mark x)) ∧
        ⇑e.toEquiv = φ v) :
    Γ.IsJoined C D (fun v => i (ρ.vertex v) ∘ φ v)
      fun k => j (ρ.edge k) ∘ turnRound (ρ.turned k) := by
  have hnode (v) (hv : ¬ Γ.IsPoint v) : Sym2.map (i (ρ.vertex v) ∘ φ v) '' (C v).nodePairs =
      Sym2.map (i (ρ.vertex v)) '' (C' (ρ.vertex v)).nodePairs := by
    obtain ⟨e, he, -, h⟩ := hφ v hv
    rw [← he, ← h, Sym2.map_comp, image_comp]
  have hmark (v) (hv : ¬ Γ.IsPoint v) (x) :
      φ v ((C v).mark x) = (C' (ρ.vertex v)).mark (hρ.label v x) := by
    obtain ⟨e, -, he, h⟩ := hφ v hv
    rw [he, h]
  have hend (s : E × Bool) : j (ρ.edge s.1) (turnRound (ρ.turned s.1) (endPoint s.2)) =
      j (ρ.newEnd s).1 (endPoint (ρ.newEnd s).2) := by
    rw [turnRound_endPoint]
    rfl
  refine ⟨fun v hv => ?_, fun k => ?_, ?_, fun z => ?_, fun v x y hv hx => ?_, fun y s hy hs => ?_⟩
  · obtain ⟨e, -, -, h⟩ := hφ v hv
    obtain ⟨h₁, h₂⟩ := hA.curve _ (mt hρ.isPoint_iff.1 hv)
    rw [← h]
    exact ⟨h₁.comp e.mdifferentiable_toFun, h₂.comp (biholHomeomorph e).isOpenEmbedding⟩
  · exact ⟨(hA.cover _).1.comp (mdifferentiable_turnRound _),
      (hA.cover _).2.comp (isOpenEmbedding_turnRound _)⟩
  · choose e he he' h using fun v : {v // ¬ Γ.IsPoint v} => hφ v v.2
    convert hA.bijective.comp (Equiv.sumCongr
      (Equiv.sigmaCongr (ρ.vertex.subtypeEquiv fun v => not_congr hρ.isPoint_iff.symm)
        fun v => (e v).toEquiv) (ρ.edge.prodShear fun k => .ofBijective _
          (bijective_turnRound (ρ.turned k)))).bijective using 1
    ext (⟨v, x⟩ | p)
    · exact congrArg (i (ρ.vertex v)) (congrFun (h v) x).symm
    · rfl
  · refine (hA.mem_nodePairs z).trans (Iff.symm ?_)
    refine or_congr (ρ.vertex.exists_congr fun v => ?_)
      (or_congr (ρ.vertex.exists_congr fun v => (hρ.label v).exists_congr fun x =>
        ρ.newEnd.exists_congr fun s => ?_)
        (ρ.newEnd.exists_congr fun s => ρ.newEnd.exists_congr fun t => ?_))
    · exact (and_congr_right fun hv => by rw [hnode v hv]).trans
        (and_congr_left' (not_congr hρ.isPoint_iff.symm))
    · refine (and_congr_right fun hv => ?_).trans
        (and_congr_left' (not_congr hρ.isPoint_iff.symm))
      rw [comp_apply, comp_apply, hmark v hv, hend]
      exact and_congr_left' (hρ.getElem?_slots_label hv x (.inl s)).symm
    · have h₁ := hρ.slotVertex (.inl s)
      have h₂ := hρ.slotVertex (.inl t)
      rw [comp_apply, comp_apply, hend, hend]
      refine and_congr ρ.newEnd.injective.ne_iff.symm (and_congr ?_ (and_congr_left' ?_))
      · exact (ρ.vertex.apply_eq_iff_eq.symm.trans (by rw [← h₁, ← h₂]; rfl))
      · exact hρ.isPoint_iff.symm.trans (by rw [← h₁]; rfl)
  · rw [hA.mark_curve _ (hρ.label v x) y (mt hρ.isPoint_iff.1 hv)
      ((hρ.getElem?_slots_label hv x (.inr y)).2 hx), comp_apply, hmark v hv]
  · have h₁ := hρ.slotVertex (.inr y)
    have h₂ := hρ.slotVertex (.inl s)
    refine (hA.mark_cover y (ρ.newEnd s) (h₁.trans ((congrArg _ hy).trans h₂.symm)) ?_).trans
      (hend s).symm
    exact h₂ ▸ hρ.isPoint_iff.2 hs

end GromovWitten.CurveGraph
