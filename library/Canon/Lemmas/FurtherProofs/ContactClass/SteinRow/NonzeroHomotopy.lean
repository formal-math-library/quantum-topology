/-
Homotopies without zeros on a part of a space.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.FrameChange

/-!
# Homotopies without zeros

Two maps are joined on a part of a space if a homotopy without zeros leads from the one to the other
there.  Fields of one class, carried by a local diffeomorphism and read in a frame, are joined on
every open part that misses a point.

## Main definitions

* `FurtherProofs.ContactClass.IsJoinedOn S f g`: the maps `f` and `g` are joined on `S`.

## Main results

* `FurtherProofs.ContactClass.IsJoinedOn.trans`, `FurtherProofs.ContactClass.IsJoinedOn.symm`.
* `FurtherProofs.ContactClass.isJoinedOn_of_mk_eq_mk`: fields of one class.
-/

open Set Function FloerAnalysis.SpinClass FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- The maps `f` and `g` are joined by a homotopy on `S` that has no zeros. -/
def IsJoinedOn {Z V : Type*} [TopologicalSpace Z] [TopologicalSpace V] [Zero V] (S : Set Z)
    (f g : Z → V) : Prop :=
  ∃ n : ℝ × Z → V, ContinuousOn n (Icc 0 1 ×ˢ S) ∧ (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ S, n p ≠ 0) ∧
    ∀ q ∈ S, n (0, q) = f q ∧ n (1, q) = g q

namespace IsJoinedOn

variable {Z V : Type*} [TopologicalSpace Z] [TopologicalSpace V] [Zero V] {S : Set Z}
  {f g h : Z → V}

/-- The homotopy backwards. -/
theorem symm (hfg : IsJoinedOn S f g) : IsJoinedOn S g f := by
  obtain ⟨n, hn, hn0, hn1⟩ := hfg
  have hm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ S, (1 - p.1, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ S := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  refine ⟨fun p => n (1 - p.1, p.2), hn.comp (by fun_prop) hm, fun p hp => hn0 _ (hm p hp),
    fun q hq => ?_⟩
  simp only [sub_zero, sub_self]
  exact (hn1 q hq).symm

/-- One homotopy after another. -/
theorem trans (hfg : IsJoinedOn S f g) (hgh : IsJoinedOn S g h) : IsJoinedOn S f h := by
  obtain ⟨n, hn, hn0, hn1⟩ := hfg
  obtain ⟨m, hm, hm0, hm1⟩ := hgh
  have h₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ S, p.1 ≤ 1 / 2 → (2 * p.1, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ S :=
    fun p hp h => ⟨⟨by linarith [hp.1.1], by linarith⟩, hp.2⟩
  have h₂ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ S, 1 / 2 ≤ p.1 → (2 * p.1 - 1, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ S :=
    fun p hp h => ⟨⟨by linarith, by linarith [hp.1.2]⟩, hp.2⟩
  refine ⟨fun p => if p.1 ≤ 1 / 2 then n (2 * p.1, p.2) else m (2 * p.1 - 1, p.2), ?_,
    fun p hp => ?_, fun q hq => ⟨?_, ?_⟩⟩
  · refine ContinuousOn.if (fun p hp => ?_) (hn.comp (by fun_prop) fun p hp => h₁ p hp.1 ?_)
      (hm.comp (by fun_prop) fun p hp => h₂ p hp.1 ?_)
    · have h : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp.2
      rw [h]
      norm_num
      exact (hn1 _ hp.1.2).2.trans (hm1 _ hp.1.2).1.symm
    · exact closure_minimal (t := {p : ℝ × Z | p.1 ≤ 1 / 2}) (fun _ h => h)
        (isClosed_le continuous_fst continuous_const) hp.2
    · exact closure_minimal (t := {p : ℝ × Z | 1 / 2 ≤ p.1}) (fun _ h => (not_le.1 h).le)
        (isClosed_le continuous_const continuous_fst) hp.2
  · beta_reduce
    split <;> rename_i h'
    · exact hn0 _ (h₁ p hp h')
    · exact hm0 _ (h₂ p hp (not_le.1 h').le)
  · simpa using (hn1 q hq).1
  · norm_num
    exact (hm1 q hq).2

/-- The homotopy after a map. -/
theorem comp {Z' : Type*} [TopologicalSpace Z'] {S' : Set Z'} {φ : Z' → Z}
    (hfg : IsJoinedOn S f g) (hφ : ContinuousOn φ S') (hm : MapsTo φ S' S) :
    IsJoinedOn S' (f ∘ φ) (g ∘ φ) := by
  obtain ⟨n, hn, hn0, hn1⟩ := hfg
  refine ⟨fun p => n (p.1, φ p.2), hn.comp (continuousOn_fst.prodMk
    (hφ.comp continuousOn_snd fun p hp => hp.2)) fun p hp => ⟨hp.1, hm hp.2⟩,
    fun p hp => hn0 _ ⟨hp.1, hm hp.2⟩, fun q hq => hn1 _ (hm hq)⟩

/-- Only the values on the part count. -/
theorem congr {f' g' : Z → V} (hfg : IsJoinedOn S f g) (hf : EqOn f f' S) (hg : EqOn g g' S) :
    IsJoinedOn S f' g' := by
  obtain ⟨n, hn, hn0, hn1⟩ := hfg
  exact ⟨n, hn, hn0, fun q hq => ⟨(hn1 q hq).1.trans (hf hq), (hn1 q hq).2.trans (hg hq)⟩⟩

end IsJoinedOn

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [ConnectedSpace Y] [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {e' : Fin 3 → (x : Y') → TangentSpace (𝓡 3) x}

/-- **Fields of one class**, carried by a local diffeomorphism, are joined where it misses a
point. -/
theorem isJoinedOn_of_mk_eq_mk (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    {u v : ∀ x : Y, TangentSpace (𝓡 3) x} {hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u}
    {hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v}
    (h : Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv) {Ψ : Y → Y'}
    {U : Set Y} (hU : IsOpen U) (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ U)
    (hinj : ∀ x ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) Ψ x)) {x₀ : Y} (hx₀ : x₀ ∉ U) :
    IsJoinedOn U (fun x => frameChange he' e Ψ x (frameMap he x (u x)))
      fun x => frameChange he' e Ψ x (frameMap he x (v x)) := by
  obtain ⟨F, hF, hF0, hF1⟩ := (Quotient.exact h : SmoothEulerStructure.Homologous (𝓡 3) u v) x₀
  rw [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff] at hF hF0 hF1
  have hne : ∀ x ∈ U, x ∈ ({x₀} : Set Y)ᶜ := fun x hx e => hx₀ (e ▸ hx)
  refine ⟨fun p => frameChange he' e Ψ p.2 (frameMap he p.2 (F p.1 p.2)), ?_, fun p hp => ?_,
    fun x hx => ?_⟩
  · have h1 : ContinuousOn (fun p : ℝ × Y => frameChange he' e Ψ p.2) (Icc 0 1 ×ˢ U) :=
      (continuousOn_frameChange he' he hU hΨ).comp continuousOn_snd fun p hp => hp.2
    have h2 := (continuous_frameMap he).comp_continuousOn (hF.mono (prod_mono le_rfl hne))
    exact h1.clm_apply h2
  · have h1 := (hF0 p.1 hp.1 p.2 (hne _ hp.2)).1
    beta_reduce
    rw [frameMap_apply, frameChange_frameCoord]
    exact frameCoord_ne_zero he' fun h0 => h1 (hinj _ hp.2 (h0.trans (map_zero _).symm))
  · exact ⟨congrArg (fun w => frameChange he' e Ψ x (frameMap he x w)) (hF1 x (hne x hx)).1,
      congrArg (fun w => frameChange he' e Ψ x (frameMap he x w)) (hF1 x (hne x hx)).2⟩

end FurtherProofs.ContactClass

end
