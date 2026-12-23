import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.AdaptedCut
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.SaddlePotential
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.RationalSphereOfCohomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Pieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.SpinCut

/-!
# Splitting off the first two-handle

A negative definite cobordism of at least two two-handles between rational homology spheres is
cut just above its lowest critical value.  Both pieces are without first rational cohomology, so
the level is a rational homology sphere and both pieces are negative definite.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.exists_isGluing_firstHandle`
* `FurtherProofs.DInvariant.FloerAnalysis.exists_firstHandle`: the input `hfirst` of
  `FurtherProofs.DInvariant.FloerAnalysis.raisesCorrectionTerm_twoHandles`.
-/

open scoped Manifold ContDiff

open Set Function AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- Upside down the indices two stay two. -/
private theorem two_le_morseIndexB_upsideDown {W : BordismB M N}
    (F : BordismB.AdaptedMorseFunction W)
    (hF : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 2)
    (x : W.upsideDown.carrier)
    (hx : Manifold.IsCriticalPoint (𝓡∂ 4) F.upsideDown.toFun x) :
    2 ≤ Manifold.morseIndexB (𝓡∂ 4) F.upsideDown.toFun x := by
  have hx' := (Manifold.isCriticalPoint_const_sub_iff 1).1 hx
  have hadd : Manifold.morseIndexB (𝓡∂ 4) F.upsideDown.toFun x +
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 4 := F.morseIndexB_upsideDown_add hx'
  have := hF x hx'
  omega

/-- **The first two-handle.**  A negative definite cobordism of `k + 2` two-handles between
rational homology spheres is glued, along a rational homology sphere, from negative definite
cobordisms of one and of `k + 1` two-handles. -/
theorem exists_isGluing_firstHandle {k : ℕ} (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (hk : HasTwoHandles W (k + 2)) :
    ∃ (L : BordismB.ClosedOrientedManifold 3) (W₁ : BordismB M L) (W₂ : BordismB L N)
      (j₁ : W₁.carrier → W.carrier) (j₂ : W₂.carrier → W.carrier),
      BordismB.IsGluing W₁ W₂ W j₁ j₂ ∧
      Manifold3.IsRationalHomologySphere (𝓡 3) L.carrier ∧
      IsNegativeDefinite W₁.orientation ∧ HasTwoHandles W₁ 1 ∧
      IsNegativeDefinite W₂.orientation ∧ HasTwoHandles W₂ (k + 1) := by
  obtain ⟨F, hF, hcard⟩ := hk
  set C := {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} with hC
  have hfin : C.Finite := finite_of_ncard_ne_zero (by omega)
  have hne : C.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hval : ∀ x ∈ C, F.toFun x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have hb : x ∉ (𝓡∂ 4).boundary W.carrier :=
      ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left (F.isInteriorPoint x hx)
    rw [W.boundary_eq, ← F.preimage_zero, ← F.preimage_one] at hb
    exact ⟨(F.mem_Icc x).1.lt_of_ne fun e => hb (Or.inl e.symm),
      (F.mem_Icc x).2.lt_of_ne fun e => hb (Or.inr e)⟩
  obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image C F.toFun hfin hne
  -- a level between the lowest critical value and the next
  obtain ⟨c, hc₀, hc₁, hxc, hnext⟩ :
      ∃ c, 0 < c ∧ c < 1 ∧ F.toFun x₀ < c ∧ ∀ x ∈ C \ {x₀}, c < F.toFun x := by
    have hne' : (C \ {x₀}).Nonempty := by
      refine nonempty_of_ncard_ne_zero ?_
      rw [ncard_sdiff_singleton_of_mem hx₀]
      omega
    obtain ⟨x₁, hx₁, hmin₁⟩ := exists_min_image (C \ {x₀}) F.toFun hfin.sdiff hne'
    have hlt : F.toFun x₀ < F.toFun x₁ :=
      (hmin x₁ hx₁.1).lt_of_ne fun e => hx₁.2 (F.injOn hx₀ hx₁.1 e).symm
    have h₀ := hval x₀ hx₀
    have h₁ := hval x₁ hx₁.1
    exact ⟨(F.toFun x₀ + F.toFun x₁) / 2, by linarith [h₀.1, h₁.1], by linarith [h₀.2, h₁.2],
      by linarith, fun x hx => by linarith [hmin₁ x hx]⟩
  have hreg : ∀ x, F.toFun x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F.toFun x :=
    fun x e hx => by
      by_cases h : x = x₀
      · exact hxc.ne (h ▸ e)
      · exact (hnext x ⟨hx, h⟩).ne e.symm
  obtain ⟨L, W₁, W₂, j₁, j₂, F₁, F₂, hglue, hr₁, hr₂, hC₁, hI₁, hC₂, hI₂⟩ :=
    F.exists_isGluing_of_regular hc₀ hc₁ hreg
  have hlow : C ∩ {x | F.toFun x ∈ Ioo 0 c} = {x₀} := by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2
      ⟨hx₀, (hval x₀ hx₀).1, hxc⟩)
    by_contra h
    exact lt_asymm hx.2.2 (hnext x ⟨hx.1, h⟩)
  have hhigh : C ∩ {x | F.toFun x ∈ Ioo c 1} = C \ {x₀} :=
    Subset.antisymm (fun x hx => ⟨hx.1, fun e => lt_asymm hx.2.1 (e ▸ hxc)⟩)
      fun x hx => ⟨hx.1, hnext x hx, (hval x hx.1).2⟩
  have hF₁ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F₁.toFun w →
      Manifold.morseIndexB (𝓡∂ 4) F₁.toFun w = 2 := fun w hw => by
    have hm : j₁ w ∈ C ∩ {x | F.toFun x ∈ Ioo 0 c} := hC₁.le hw
    exact (hI₁ w hw).trans (hF _ hm.1)
  have hF₂ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F₂.toFun w →
      Manifold.morseIndexB (𝓡∂ 4) F₂.toFun w = 2 := fun w hw => by
    have hm : j₂ w ∈ C ∩ {x | F.toFun x ∈ Ioo c 1} := hC₂.le hw
    exact (hI₂ w hw).trans (hF _ hm.1)
  have h₁ : HasTwoHandles W₁ 1 := by
    refine ⟨F₁, hF₁, ?_⟩
    rw [hC₁, ← hC, hlow, ncard_preimage_of_injective_subset_range hglue.injective_left,
      ncard_singleton]
    exact singleton_subset_iff.2 (hr₁ ▸ hxc.le)
  have h₂ : HasTwoHandles W₂ (k + 1) := by
    refine ⟨F₂, hF₂, ?_⟩
    rw [hC₂, ← hC, hhigh, ncard_preimage_of_injective_subset_range hglue.injective_right,
      ncard_sdiff_singleton_of_mem hx₀, hcard]
    · rfl
    · exact hr₂ ▸ fun x hx => (hnext x hx).le
  -- no first cohomology of the pieces
  have hu₁ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F₁.toFun w →
      2 ≤ Manifold.morseIndexB (𝓡∂ (3 + 1)) F₁.toFun w := fun w hw => (hF₁ w hw).ge
  have hd₁ := two_le_morseIndexB_upsideDown F₁ hF₁
  have hd₂ := two_le_morseIndexB_upsideDown F₂ hF₂
  have := hM.subsingleton_singularCohomologyB_one
  have := hM.subsingleton_singularCohomologyB_two M.orientation
  have hW₁ : Subsingleton (singularCohomologyB ℚ W₁.carrier ℚ 1) :=
    F₁.subsingleton_singularCohomologyB_one hu₁
  have hW₂ : Subsingleton (singularCohomologyB ℚ W₂.carrier ℚ 1) := by
    have : Subsingleton (singularCohomologyB ℚ N.reverse.carrier ℚ 1) :=
      hN.subsingleton_singularCohomologyB_one
    exact F₂.upsideDown.subsingleton_singularCohomologyB_one hd₂
  -- the level is connected
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have hMp : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hLne : Nonempty L.carrier := by
    obtain ⟨y₀⟩ := hMp.nonempty
    obtain ⟨y, -⟩ := F₁.upsideDown.exists_joined_inEnd hd₁ (W₁.inEnd y₀)
    exact ⟨y⟩
  have hLp : PathConnectedSpace L.carrier := by
    refine ⟨hLne, fun y y' => ?_⟩
    obtain ⟨z, hz⟩ := F₁.exists_joined_inEnd hu₁ (W₁.outEnd y)
    obtain ⟨z', hz'⟩ := F₁.exists_joined_inEnd hu₁ (W₁.outEnd y')
    exact F₁.upsideDown.joined_of_joined_inEnd hd₁ (y := y) (y' := y')
      ((hz.symm.trans ((hMp.joined z z').map W₁.inEnd.continuous)).trans hz')
  have : Subsingleton (singularCohomologyB ℚ L.carrier ℚ 1) :=
    subsingleton_singularCohomologyB_middle hglue hW
  have hL : Manifold3.IsRationalHomologySphere (𝓡 3) L.carrier :=
    Manifold3.isRationalHomologySphere_of_subsingleton_singularCohomologyB_one
  exact ⟨L, W₁, W₂, j₁, j₂, hglue, hL,
    isNegativeDefinite_left_of_subsingleton_one hglue hW hM hL, h₁,
    isNegativeDefinite_right_of_subsingleton_one hglue hW hL hN, h₂⟩

/-- The input `hfirst` of
`FurtherProofs.DInvariant.FloerAnalysis.raisesCorrectionTerm_twoHandles`. -/
theorem exists_firstHandle
    (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (hk : HasTwoHandles W (k + 2)) :
    ∃ (L : BordismB.ClosedOrientedManifold 3) (W₁ : BordismB M L) (W₂ : BordismB L N),
      Manifold3.IsRationalHomologySphere (𝓡 3) L.carrier ∧
      IsNegativeDefinite W₁.orientation ∧ HasTwoHandles W₁ 1 ∧
      IsNegativeDefinite W₂.orientation ∧ HasTwoHandles W₂ (k + 1) ∧ HasSpinCuts W₁ W₂ W := by
  obtain ⟨L, W₁, W₂, j₁, j₂, hglue, hL, hn₁, h₁, hn₂, h₂⟩ :=
    exists_isGluing_firstHandle W hM hN hW hk
  exact ⟨L, W₁, W₂, hL, hn₁, h₁, hn₂, h₂,
    hasSpinCuts_of_isGluing hglue hM hL hN⟩

end FurtherProofs.DInvariant.FloerAnalysis

end
