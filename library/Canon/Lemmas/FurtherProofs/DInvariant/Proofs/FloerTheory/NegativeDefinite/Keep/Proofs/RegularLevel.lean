import Canon.Lemmas.Bordism.UpsideDown
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.AdaptedCut
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.SaddlePotential
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Proofs.RegularEnds

/-!
# Levels of a cut

A level at which a bordism is cut is the middle end of the cut.  A level below all the critical
values is homeomorphic to the incoming end.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.nonempty_homeomorph_level`: the level of a
  cut.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.nonempty_homeomorph_lowLevel`: a level
  below the critical values. -/

open Set Function Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M N L : BordismB.ClosedOrientedManifold 3}

/-- **The level of a cut** is the middle end. -/
theorem nonempty_homeomorph_level {W : BordismB M N} {W₁ : BordismB M L} {W₂ : BordismB L N}
    {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
    (h : BordismB.IsGluing W₁ W₂ W j₁ j₂) {f : W.carrier → ℝ} {c : ℝ}
    (h₁ : range j₁ = {x | f x ≤ c}) (h₂ : range j₂ = {x | c ≤ f x}) :
    Nonempty (L.carrier ≃ₜ {x : W.carrier // f x = c}) := by
  have hj : ∀ y, j₁ (W₁.outEnd y) = j₂ (W₂.inEnd y) := fun y => (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hmem : ∀ y, f (j₁ (W₁.outEnd y)) = c := fun y => by
    refine le_antisymm (h₁.le (mem_range_self _)) ?_
    rw [hj]
    exact h₂.le (mem_range_self _)
  set e : L.carrier → {x : W.carrier // f x = c} := fun y => ⟨j₁ (W₁.outEnd y), hmem y⟩
  have hinj : Injective e := fun y y' hy => congrArg Prod.snd (W₁.injective_outCollar
    (h.injective_left (congrArg Subtype.val hy)) :
      ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier) = (Manifold.halfLineMk 0, y'))
  have hsurj : Surjective e := fun x => by
    obtain ⟨w₁, hw₁⟩ : x.1 ∈ range j₁ := by rw [h₁]; exact x.2.le
    obtain ⟨w₂, hw₂⟩ : x.1 ∈ range j₂ := by rw [h₂]; exact x.2.ge
    obtain ⟨y, rfl, -⟩ := (h.eq_iff w₁ w₂).1 (hw₁.trans hw₂.symm)
    exact ⟨y, Subtype.ext hw₁⟩
  exact ⟨((h.continuous_left.comp W₁.outEnd.continuous).subtype_mk hmem).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective e ⟨hinj, hsurj⟩)⟩

/-- **A level below the critical values** is homeomorphic to the connected incoming end. -/
theorem nonempty_homeomorph_lowLevel [ConnectedSpace M.carrier] {W : BordismB M N}
    (F : BordismB.AdaptedMorseFunction W) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hno : ∀ x, F.toFun x ≤ c → ¬Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x) :
    Nonempty (M.carrier ≃ₜ {x : W.carrier // F.toFun x = c}) := by
  obtain ⟨L, W₁, W₂, j₁, j₂, F₁, F₂, hglue, hr₁, hr₂, hC₁, -, -, -⟩ :=
    F.exists_isGluing_of_regular hc₀ hc₁ fun x hx => hno x hx.le
  have hno₁ : ∀ w, ¬Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F₁.toFun w := fun w hw => by
    have hm : j₁ w ∈ {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} ∩
        {x | F.toFun x ∈ Ioo 0 c} := hC₁.le hw
    exact hno _ hm.2.2.le hm.1
  have hu : ∀ w, Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F₁.toFun w →
      2 ≤ Manifold.morseIndexB (𝓡∂ (3 + 1)) F₁.toFun w := fun w hw => absurd hw (hno₁ w)
  have hd : ∀ w : W₁.upsideDown.carrier,
      Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F₁.upsideDown.toFun w →
      2 ≤ Manifold.morseIndexB (𝓡∂ (3 + 1)) F₁.upsideDown.toFun w := fun w hw =>
    absurd ((Manifold.isCriticalPoint_const_sub_iff 1).1 hw) (hno₁ w)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have hMp : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hLne : Nonempty L.carrier := by
    obtain ⟨y₀⟩ := hMp.nonempty
    obtain ⟨y, -⟩ := F₁.upsideDown.exists_joined_inEnd hd (W₁.inEnd y₀)
    exact ⟨y⟩
  have hWp : PathConnectedSpace W₁.carrier := by
    refine ⟨⟨W₁.inEnd (Classical.arbitrary _)⟩, fun x y => ?_⟩
    obtain ⟨a, ha⟩ := F₁.exists_joined_inEnd hu x
    obtain ⟨b, hb⟩ := F₁.exists_joined_inEnd hu y
    exact (ha.symm.trans ((hMp.joined a b).map W₁.inEnd.continuous)).trans hb
  have : PathConnectedSpace L.carrier :=
    ⟨hLne, fun y y' => F₁.upsideDown.joined_of_joined_inEnd hd (y := y) (y' := y')
      (PathConnectedSpace.joined (W₁.outEnd y) (W₁.outEnd y'))⟩
  obtain ⟨e₁⟩ := nonempty_homeomorph_of_regular F₁ hno₁
  obtain ⟨e₂⟩ := nonempty_homeomorph_level hglue hr₁ hr₂
  exact ⟨e₁.trans e₂⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
