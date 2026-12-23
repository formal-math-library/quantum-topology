/-
Flat bands follow the collar of a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatFramings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkStates

/-!
# Flat bands follow the collar

* `FurtherTheorems.GraphLikeBasis.IsFlatFraming.exists_isVertical`: the curves at level zero of flat
  bands follow the collar near the rim and end in the banded points.
-/

open Set Function BordismB WRT

namespace FurtherTheorems.GraphLikeBasis

variable {F ι : Type*} {S E : ExtendedSurface} {P : BandedPoints S}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {s : Finset ι} {Z : ι → Set F}
  {l : ι → ℝ} {C : Set F} {T K : Set H.toBordismB.carrier}

/-- **The curves of flat bands follow the collar near the rim**, and they end in the banded
points. -/
theorem IsFlatFraming.exists_isVertical (h : IsFlatFraming P H κ s Z l C T K) (hκ : Injective κ)
    {d : ℝ} (hd : 0 < d) (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < d →
        ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ)) (hl : ∀ q ∈ s, 0 < l q) :
    ∃ ε > 0, IsVertical H κ ε C ∧
      ∀ y ∈ levelZero H κ, shadow H κ 0 y ∈ C → ∃ i, y ∈ P.interval i '' Icc (-1) 1 := by
  obtain ⟨ε, hε, hK⟩ := h.framing.exists_straight H.toBordismB.isCollarMap_outCollar
  have key : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 (min d ε),
      shadow H κ r y ∈ C ↔ ∃ i, P.cable i 0 = y := fun y hy r hr => by
    have hr' := Manifold.halfLineCoord_mk_of_nonneg hr.1
    rw [← (hK (Manifold.halfLineMk r, y) (hr'.trans_lt (hr.2.trans_le (min_le_right _ _)))).2,
      ← hκ.mem_set_image, h.curves]
    have h1 := (hlev (Manifold.halfLineMk r, y)
      (hr'.trans_lt (hr.2.trans_le (min_le_left _ _)))).2 hy
    refine ⟨fun h2 => Or.inl ⟨h2, h1⟩, fun h2 => h2.elim And.left fun h2 => ?_⟩
    obtain ⟨q, hq, h2⟩ := mem_iUnion₂.1 h2
    exact ((hl q hq).ne (h1.symm.trans h2.2)).elim
  have h0 : (0 : ℝ) ∈ Ico 0 (min d ε) := ⟨le_rfl, lt_min hd hε⟩
  refine ⟨_, h0.2, fun y hy r hr => (key y hy r hr).trans (key y hy 0 h0).symm, fun y hy hC => ?_⟩
  obtain ⟨i, rfl⟩ := (key y hy 0 h0).1 hC
  exact ⟨_, mem_image_of_mem _ (Skein.cableStrand_mem_Icc _ (by norm_num))⟩

end FurtherTheorems.GraphLikeBasis
