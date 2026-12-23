/-
Surgery steps between diagrams, read on a based surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeDescent
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LoopAction
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ReadLevels
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.SurgeryStep

/-!
# Surgery steps on a based surface

A surgery step keeps the lower handlebody of a diagram that is read on a based surface and exchanges
one circle of the upper one.

## Main results

* `FurtherProofs.FloerNaturality.exists_isCircleExchange_of_isSurgeryStep`: surgery steps.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherProofs.RibbonDiagrams
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {V X : Body F}

/-- **An exchange of one circle** of a complete system of a handlebody. -/
theorem Body.IsReadBy.exists_isCircleExchange {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {w : S} {n : ℕ}
    {b g : Fin n → Circle → S} (hX : X.IsReadBy d b) (hw : d w = F.point)
    (h : IsDualExchange {w} b g) :
    ∃ (X' : Body F) (γ : SimpleClosedCurve (𝓡 2) F), X'.IsReadBy d g ∧ IsCircleExchange X X' γ := by
  have : CompactSpace S := d.symm.toHomeomorph.compactSpace
  let C : MinusParity.Target := { Surface := S }
  obtain ⟨hb, hg, j, hj, ⟨p, hp⟩, hx⟩ := h
  obtain ⟨a, ha, hra⟩ := hX
  obtain ⟨a', hra', hdis, hpt, hcon⟩ := exists_curves_of_isSystem hw hg
  obtain ⟨X', hX'⟩ := Body.exists_isOfSystem hdis hpt hcon
  have ha' : X'.IsCompleteSystem a' := ⟨ha.pos, ha.isOfType, hX'⟩
  have hr : ∀ {c : Circle → S} (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      d '' range c = (MinusParity.circleCurve (C := C) d.symm h).range := fun h => by
    rw [← MinusParity.image_range_circleCurve (C := C) d.symm h, ← image_comp]
    simp
  have ht : (a j).IsTransverse (a' j) :=
    (MinusParity.isTransverse_circleCurve (C := C) d.symm (hb.isSmoothEmbedding j)
      (hg.isSmoothEmbedding j) hx).of_range_eq ((hra j).trans (hr _)) ((hra' j).trans (hr _))
  have hone : ∃ x, (a j).range ∩ (a' j).range = {x} :=
    ⟨d p, by rw [hra, hra', ← image_inter (f := d) d.injective, hp, image_singleton]⟩
  have heq : ∀ i ≠ j, (a i).range = (a' i).range := fun i hi => by rw [hra, hra', hj i hi]
  refine ⟨X', a' j, ⟨a', ha', hra'⟩, n, a, a', j, rfl, ⟨ha, ha', fun i i' hii' => ?_, fun i => ?_⟩,
    heq, ht, hone⟩
  · by_cases hi : i = j
    · rw [← heq i' fun h => hii' (hi.trans h.symm)]
      exact ha.isOfSystem.1 hii'
    · rw [heq i hi]
      exact hdis hii'
  · by_cases hi : i = j
    · subst hi
      obtain ⟨z, hz⟩ := Body.exists_loopRepresents (F := F) (a' i)
      exact .inr ⟨Body.bounds_iff.2 ⟨z, Subgroup.mem_top z, hz⟩, ht, hone⟩
    · exact .inl (heq i hi)

/-- **Surgery steps** exchange one circle of the upper handlebody. -/
theorem exists_isCircleExchange_of_isSurgeryStep {D D' : PointedDiagram} (hk : D.k = 1)
    (h : IsSurgeryStep D D') {m : Fin D.k} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (hd : F.IsReadOn (D.w m) d) (hV : V.IsReadBy d D.lower) (hX : X.IsReadBy d D.upper) :
    ∃ (m' : Fin D'.k) (d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (X' : Body F)
      (γ : SimpleClosedCurve (𝓡 2) F), F.IsReadOn (D'.w m') d' ∧ V.IsReadBy d' D'.lower ∧
        X'.IsReadBy d' D'.upper ∧ IsCircleExchange X X' γ := by
  obtain ⟨hdd, φ, b, g, hφ, hw, hl, hb, hx, hg⟩ := h
  obtain ⟨hk', m', hr, hd', key⟩ := exists_isReadOn_of_image hk hφ hw hd
  obtain ⟨X', γ, hX', hγ⟩ := (key hx.1 hb hX).exists_isCircleExchange hd'.map_point (hr ▸ hx)
  obtain ⟨hl', hu'⟩ := isSystem_cast hk' hdd
  exact ⟨m', _, X', γ, hd', .of_cast hdd (key hl' hl hV),
    .of_cast hdd (hX'.of_systemsJoined hd'.map_point (hr ▸ hu') (hr ▸ hg)), hγ⟩

end FurtherProofs.FloerNaturality

end
