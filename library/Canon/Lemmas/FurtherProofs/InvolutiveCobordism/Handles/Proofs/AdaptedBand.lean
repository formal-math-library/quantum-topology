/-
The band of an adapted Morse function and its critical points in the order of the indices.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Ordered
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.Proofs.ConnectedHandles.BandCopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Collared

/-!
# One-handles before two-handles

An adapted Morse function of a connected four-dimensional bordism is made a collared height with
the same critical points and copied to a band of the closed double.  There its critical points are
brought into the order of their indices.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_isBandCopy`: the band.
* `FurtherProofs.InvolutiveCobordism.exists_separated`: a level between the one- and the
  two-handles.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open FurtherProofs.DInvariant

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}

/-- At a critical point of an adapted function the Hessian in a chart is non-degenerate. -/
theorem isNondegenerateCriticalPoint (F : BordismB.AdaptedMorseFunction W) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x) :
    Canon.IsNondegenerateCriticalPoint (𝓡∂ 4) F.toFun x := by
  obtain ⟨hi, -, hF⟩ := F.nondegenerate x hx
  refine ⟨hi, F.contMDiff_toFun.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top), hx,
    fun u hu => by_contra fun hne => ?_⟩
  obtain ⟨v, hv⟩ := hF u hne
  have hr : range (𝓡∂ 4) ∈ 𝓝 (extChartAt (𝓡∂ 4) x x) := mem_interior_iff_mem_nhds.1 hi
  rw [Manifold.chartHessianB, fderivWithin_of_mem_nhds hr, EventuallyEq.fderiv_eq
    ((eventually_mem_nhds_iff.2 hr).mono fun _ h => fderivWithin_of_mem_nhds h)] at hv
  exact hv (hu v)

variable [ConnectedSpace W.carrier] [Nonempty M.carrier] [Nonempty N.carrier]

/-- **The band of an adapted Morse function.** -/
theorem exists_isBandCopy (F : BordismB.AdaptedMorseFunction W) :
    ∃ (G : BordismB.AdaptedMorseFunction W) (δ : ℝ) (X : Type) (_ : TopologicalSpace X)
      (_ : T2Space X) (_ : CompactSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X)
      (_ : IsManifold (𝓡 4) ∞ X) (j : W.carrier → X) (g : X → ℝ) (O : Set X),
      BordismB.IsCollaredHeight W G.toFun δ ∧ BordismB.IsBandCopy W G.toFun (δ / 2) j g O ∧
      InjOn g ({z | Manifold.IsCriticalPoint (𝓡 4) g z} ∩ O) ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x ↔
        Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x) ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x → G.toFun x ∈ Icc δ (1 - δ) ∧
        Manifold.morseIndexB (𝓡∂ 4) G.toFun x = Manifold.morseIndexB (𝓡∂ 4) F.toFun x := by
  obtain ⟨G, δ, hh, hcr, hidx⟩ := FloerTheory.NegativeDefinite.exists_collared_adapted W F
  have hreg : ∀ x ∈ W.collarNhd δ, ¬Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x := fun x hx =>
    W.not_isCriticalPoint_of_mem_collarNhd (a := 0) (b := 1)
      (fun p hp => by rw [hh.inCollar p hp, zero_add]) hh.outCollar hx
  obtain ⟨X, _, _, _, _, _, j, g, O, hB⟩ := hh.exists_isBandCopy G.contMDiff_toFun
    (fun x => isNondegenerateCriticalPoint G) hreg
  refine ⟨G, δ, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j, g,
    O, hh, hB, ?_, hcr, fun x hx => ⟨hh.mem_Icc x fun h => hreg x h ((hcr x).2 hx), hidx x hx⟩⟩
  rintro u ⟨hu, huO⟩ v ⟨hv, hvO⟩ e
  obtain ⟨u, hub, rfl⟩ := hB.eq_image.subset huO
  obtain ⟨v, hvb, rfl⟩ := hB.eq_image.subset hvO
  have hu' := (hB.isCriticalPoint_iff u hub).1 hu
  have hv' := (hB.isCriticalPoint_iff v hvb).1 hv
  rw [hB.apply_eq u hu', hB.apply_eq v hv'] at e
  rw [G.injOn hu' hv' e]

/-- **A level between the one- and the two-handles.** -/
theorem exists_separated (F : BordismB.AdaptedMorseFunction W)
    (hF : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x ∈ ({1, 2} : Set ℕ)) :
    ∃ (F' : BordismB.AdaptedMorseFunction W) (c : ℝ), 0 < c ∧ c < 1 ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun x →
        Manifold.morseIndexB (𝓡∂ 4) F'.toFun x = 1 ∧ F'.toFun x < c ∨
          Manifold.morseIndexB (𝓡∂ 4) F'.toFun x = 2 ∧ c < F'.toFun x := by
  obtain ⟨G, δ, X, _, _, _, _, _, j, g, O, hh, hB, hinj, hcr, hidx⟩ := exists_isBandCopy F
  obtain ⟨g', t, hg', hband, hout, hcr', hidx', hinj', ht, ht0, ht5, hval⟩ :=
    hB.isBand.exists_ordered hB.isMorse hinj hB.exists_index
  have hδ := hh.pos
  obtain ⟨F', -, hin, -, -, hF'⟩ := hB.exists_adapted hh G.contMDiff_toFun (half_pos hδ)
    (half_lt_self hδ) hg' hband hout hinj'
  refine ⟨F', t 2, by linarith [ht (show 0 < 2 by norm_num)],
    by linarith [ht (show 2 < 3 + 1 + 1 by norm_num)], fun x hx => ?_⟩
  obtain ⟨hxb, hxg, hxi⟩ := hF' x hx
  have hxO : j x ∈ O := hB.eq_image ▸ ⟨x, hxb, rfl⟩
  have hxg' := (hcr' _).1 hxg
  have hxG := (hB.isCriticalPoint_iff x hxb).1 hxg'
  obtain ⟨i, hi⟩ := hB.exists_index _ hxg'
  have hv := hval _ hxO i hxg' hi
  have hi12 := hF x ((hcr x).1 hxG)
  rw [← (hidx x ((hcr x).1 hxG)).2, hB.morseIndexB_eq x i hxG hi] at hi12
  rw [hxi i (hidx' _ i hxg' hi), (hin x hxb).eq_of_nhds]
  rcases hi12 with rfl | rfl
  · exact Or.inl ⟨rfl, hv.2⟩
  · exact Or.inr ⟨rfl, hv.1⟩

end FurtherProofs.InvolutiveCobordism

end
