/-
Surfaces carried from one three-manifold to another.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo

/-!
# Surfaces in two manifolds

Two surfaces embedded in two three-manifolds are identified on open parts by maps between the
manifolds. Where such a map preserves the orientation and carries a side of the one surface to a
side of the other, the identification preserves the orientation of the surfaces.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_openPartialHomeomorph_of_maps`: the identification.
* `FurtherProofs.InvolutiveCobordism.det_mfderiv_pos_of_preservesAt`: it preserves orientation.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace FurtherProofs.InvolutiveCobordism

open Canon FloerAnalysis FloerAnalysis.MOV

section Outward

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {i : Y → X} {k : X → Y}
  {U : Set X} {V : Set Y}

/-- A vector out of a side is carried to one out of the side that corresponds to it. -/
theorem exists_outward_map {y : Y} (hi : MDifferentiableAt (𝓡 3) (𝓡 3) i y)
    (hk : MDifferentiableAt (𝓡 3) (𝓡 3) k (i y)) (hki : ∀ᶠ z in 𝓝 y, k (i z) = z)
    (hUV : ∀ᶠ x in 𝓝 (i y), x ∈ U ↔ k x ∈ V) {v : EuclideanSpace ℝ (Fin 3)}
    (h : ∃ f : Y → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y ∧ (∀ᶠ z in 𝓝 y, z ∈ V ↔ f z < 0) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f y v) :
    ∃ f : X → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (i y) ∧ (∀ᶠ x in 𝓝 (i y), x ∈ U ↔ f x < 0) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f (i y) (differential (𝓡 3) (𝓡 3) i y v) := by
  obtain ⟨f, hf, hfV, hv⟩ := h
  have hy : k (i y) = y := hki.self_of_nhds
  have hfk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ k) (i y) := (hy.symm ▸ hf).comp _ hk
  refine ⟨f ∘ k, hfk, ?_, ?_⟩
  · filter_upwards [hUV, hk.continuousAt.eventually (hy.symm ▸ hfV)] with x h1 h2
    exact h1.trans h2
  · have h1 := differential_comp (I := 𝓡 3) hfk hi
    have h2 : f ∘ k ∘ i =ᶠ[𝓝 y] f := by filter_upwards [hki] with z hz using congrArg f hz
    rw [← ContinuousLinearMap.comp_apply, ← h1]
    exact lt_of_lt_of_eq hv (DFunLike.congr_fun h2.mfderiv_eq.symm v)

end Outward

variable {M N : ClosedOrientedManifold 3} {U : Set M.carrier} {V : Set N.carrier}
  {i : N.carrier → M.carrier} {k : M.carrier → N.carrier}
  {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {j : S₀ → M.carrier} {j' : S → N.carrier} {φ : S₀ → S} {x : S₀}

/-- Maps between two manifolds that carry open parts of two embedded surfaces to each other,
smoothly and inversely, identify these parts. -/
theorem exists_openPartialHomeomorph_of_maps [Nonempty S₀] [Nonempty S]
    (hj : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ j)
    (hj' : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ j') {O : Set S₀} {O' : Set S}
    (hO : IsOpen O) (hO' : IsOpen O') {F : M.carrier → N.carrier} {G : N.carrier → M.carrier}
    (hF : ∀ x ∈ O, G (F (j x)) = j x ∧ ∃ y ∈ O', j' y = F (j x))
    (hG : ∀ y ∈ O', F (G (j' y)) = j' y ∧ ∃ x ∈ O, j x = G (j' y))
    (hFs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (F ∘ j) O)
    (hGs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (G ∘ j') O') :
    ∃ φ : OpenPartialHomeomorph S₀ S, φ.source = O ∧ φ.target = O' ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target ∧ ∀ x ∈ O, j' (φ x) = F (j x) := by
  let p : S₀ → S := fun x => invFun j' (F (j x))
  let q : S → S₀ := fun y => invFun j (G (j' y))
  have hp {x : S₀} (hx : x ∈ O) : p x ∈ O' ∧ j' (p x) = F (j x) := by
    obtain ⟨y, hy, hyx⟩ := (hF x hx).2
    have h1 : p x = y := by rw [← leftInverse_invFun hj'.isEmbedding.injective y, hyx]
    exact h1 ▸ ⟨hy, hyx⟩
  have hq {y : S} (hy : y ∈ O') : q y ∈ O ∧ j (q y) = G (j' y) := by
    obtain ⟨x, hx, hxy⟩ := (hG y hy).2
    have h1 : q y = x := by rw [← leftInverse_invFun hj.isEmbedding.injective x, hxy]
    exact h1 ▸ ⟨hx, hxy⟩
  have hps := contMDiffOn_of_comp_embedding hj' hO (hFs.congr fun x hx => (hp hx).2)
  have hqs := contMDiffOn_of_comp_embedding hj hO' (hGs.congr fun y hy => (hq hy).2)
  exact ⟨{
    toFun := p
    invFun := q
    source := O
    target := O'
    map_source' := fun x hx => (hp hx).1
    map_target' := fun y hy => (hq hy).1
    left_inv' := fun x hx => hj.isEmbedding.injective (by
      rw [(hq (hp hx).1).2, (hp hx).2, (hF x hx).1])
    right_inv' := fun y hy => hj'.isEmbedding.injective (by
      rw [(hp (hq hy).1).2, (hq hy).2, (hG y hy).1])
    open_source := hO
    open_target := hO'
    continuousOn_toFun := hps.continuousOn
    continuousOn_invFun := hqs.continuousOn }, rfl, rfl, hps, hqs, fun x hx => (hp hx).2⟩

/-- Where an orientation preserving map of manifolds carries one surface and its side to another, so
does the identification of the surfaces. -/
theorem det_mfderiv_pos_of_preservesAt (hj : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) j x)
    (hj' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j') (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x)
    (hφj : j' ∘ φ =ᶠ[𝓝 x] k ∘ j) (hk : MDifferentiableAt (𝓡 3) (𝓡 3) k (j x))
    (hi : MDifferentiableAt (𝓡 3) (𝓡 3) i (k (j x))) (hik : ∀ᶠ y in 𝓝 (j x), i (k y) = y)
    (hki : ∀ᶠ z in 𝓝 (k (j x)), k (i z) = z) (hUV : ∀ᶠ z in 𝓝 (k (j x)), z ∈ V ↔ i z ∈ U)
    (hio : (_root_.Manifold.Orientation.ofOther N.orientation).PreservesAt
      (_root_.Manifold.Orientation.ofOther M.orientation) i (k (j x)))
    (hor : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∃ h : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (j x) ∧
        (∀ᶠ y in 𝓝 (j x), y ∈ U ↔ h y < 0) ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (j x) v) →
      IsPositiveFrame (M.orientation.orient (j x)) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) j x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) j x Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i))
    (hor' : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∃ h : N.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (j' (φ x)) ∧
        (∀ᶠ y in 𝓝 (j' (φ x)), y ∈ V ↔ h y < 0) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (j' (φ x)) v) →
      IsPositiveFrame (N.orientation.orient (j' (φ x))) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) j' (φ x) 1,
          differential 𝓘(ℝ, ℂ) (𝓡 3) j' (φ x) Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i))
    (hv : ∃ (v : EuclideanSpace ℝ (Fin 3)) (h : M.carrier → ℝ),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (j x) ∧ (∀ᶠ y in 𝓝 (j x), y ∈ U ↔ h y < 0) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (j x) v) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det := by
  have hx : i (k (j x)) = j x := hik.self_of_nhds
  refine det_mfderiv_pos_of_eventuallyEq (U := V) (V := V) (e := k ∘ j) hj' hφ hφj
    (.of_forall fun _ => .rfl) (fun v hv => ?_) hor' ?_
  · have hUV' : ∀ᶠ y in 𝓝 (i (k (j x))), y ∈ U ↔ k y ∈ V := by
      rw [hx]
      filter_upwards [hik, hk.continuousAt.eventually hUV] with y h1 h2
      rw [h2, h1]
    have h1 := exists_outward_map hi (by rwa [hx]) hki hUV' hv
    rw [hx] at h1
    have h2 := hor _ h1
    have hd (z : ℂ) : differential (𝓡 3) (𝓡 3) i (k (j x))
        (differential 𝓘(ℝ, ℂ) (𝓡 3) (k ∘ j) x z) = differential 𝓘(ℝ, ℂ) (𝓡 3) j x z := by
      have h3 : i ∘ k ∘ j =ᶠ[𝓝 x] j := by
        filter_upwards [hj.continuousAt.eventually hik] with y hy using hy
      exact (DFunLike.congr_fun (differential_comp (I := 𝓘(ℝ, ℂ)) (f := k ∘ j) (g := i) (x := x) hi
        (hk.comp x hj)) z).symm.trans (DFunLike.congr_fun h3.mfderiv_eq z)
    have hd' (m : Fin 3) : differential (𝓡 3) (𝓡 3) i (k (j x))
        (![differential 𝓘(ℝ, ℂ) (𝓡 3) (k ∘ j) x 1,
          differential 𝓘(ℝ, ℂ) (𝓡 3) (k ∘ j) x Complex.I, v] m) =
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) j x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) j x Complex.I,
          differential (𝓡 3) (𝓡 3) i (k (j x)) v] m := by
      fin_cases m
      exacts [hd 1, hd Complex.I, rfl]
    obtain ⟨hfr, hpo⟩ := (_root_.Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 hio
    refine (hpo _).2 ?_
    rw [hx]
    exact (congrArg (IsPositiveFrame (M.orientation.orient (j x))) (funext fun l => hd' _)).mpr h2
  · obtain ⟨v, h⟩ := hv
    exact ⟨_, exists_outward_map hk hi hik hUV h⟩

end FurtherProofs.InvolutiveCobordism
