/-
The orbifold of a web is nearly double.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LocalOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble
import Canon.Lemmas.FurtherProofs.WebHomology.Bifold
import Canon.Lemmas.FurtherProofs.WebHomology.Turnover

/-!
# The local groups along a web

An orbifold with the angle `π` along a web has local groups of order two on the edges and of order
four at the vertices.

## Main results

* `FurtherProofs.WebHomology.IsBifold.isSharp`: the singular points.
* `FurtherProofs.WebHomology.IsBifold.isLocallyDouble`: the local groups of links.
* `FurtherProofs.WebHomology.IsBifold.isNearlyDouble`: the local groups of webs.
-/

open scoped Manifold ContDiff Topology
open Set Filter GaugeAnalysis.WebAtlas
open InstantonWeb (signAct signGroup)

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb

/-- Local diffeomorphisms are injective near the point and carry its neighbourhoods to those of its
image. -/
private theorem exists_injOn {X Y : Type*} [TopologicalSpace X] [ChartedSpace Space X]
    [TopologicalSpace Y] [ChartedSpace Space Y] {f : X → Y} {x : X}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) :
    (∃ A ∈ 𝓝 x, InjOn f A) ∧ map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  have h1 : Φ.source ∈ 𝓝 x := Φ.open_source.mem_nhds hx
  refine ⟨⟨_, h1, hΦ.injOn_iff.2 Φ.injOn⟩, ?_⟩
  rw [hΦ hx]
  exact (map_congr (hΦ.eventuallyEq_of_mem h1)).trans
    (Φ.toOpenPartialHomeomorph.map_nhds_eq hx)

private theorem eq_or_eq : ∀ s ∈ signGroup ({1, 2} : Finset (Fin 3)), s = 1 ∨ s = ![1, -1, -1] := by
  simp only [signGroup, mem_ofPred_eq]
  decide

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [OrbifoldSpace (𝓡 3) N]
  {K V : Set N}

/-- Near the singular points of the orbifold of a web, the projection is not injective. -/
theorem IsBifold.isSharp (h : IsBifold K V) : IsSharp (𝓡 3) N := fun y => by
  rintro ⟨W, hW, hi⟩
  refine (h.mem_regular_iff y).2 fun hK => ?_
  -- near the point the half turn of an axis does not change the projection
  obtain ⟨f, F, b, hfy, hf, hF, hp⟩ : ∃ (f : Space → Cover (𝓡 3) N) (F : Space → Space)
      (b : Space → N), f 0 = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 ∧
        (∀ v, F (signAct ![1, -1, -1] v) = F v) ∧ ∀ᶠ v in 𝓝 0, proj (f v) = b (F v) := by
    by_cases hy : proj y ∈ V
    · obtain ⟨f, b, h1, h2, -, h3⟩ := h.exists_vertex hy
      exact ⟨f, vertexMap, b, h1, h2, fun v => ((vertexMap_eq_iff _ _).2
        ⟨_, ⟨by simp, by decide⟩, rfl⟩).symm, h3⟩
    · obtain ⟨f, b, h1, h2, -, h3⟩ := h.exists_edge ⟨hK, hy⟩
      exact ⟨f, sq, b, h1, h2, fun v => ((sq_eq_iff _ _).2
        ⟨_, ⟨by decide, by decide⟩, rfl⟩).symm, h3⟩
  obtain ⟨⟨A, hA, hfA⟩, hm⟩ := exists_injOn hf
  have h1 : ∀ᶠ v in 𝓝 (0 : Space), v ∈ A ∧ f v ∈ W ∧ proj (f v) = b (F v) := by
    have h2 : ∀ᶠ v in 𝓝 (0 : Space), f v ∈ W := (hm.trans (congrArg 𝓝 hfy)).le hW
    filter_upwards [hA, h2, hp] with v h3 h4 h5 using ⟨h3, h4, h5⟩
  let c (t : ℝ) : Space := !₂[0, t, 0]
  have hc (t : ℝ) : signAct ![1, -1, -1] (c t) = c (-t) := by
    ext k
    fin_cases k <;> simp [c]
  have h2 : Tendsto c (𝓝 0) (𝓝 0) := by
    have h3 : Continuous c := by fun_prop
    convert h3.tendsto 0
    ext k
    fin_cases k <;> rfl
  have h3 : ∀ᶠ t : ℝ in 𝓝 0, t = 0 := by
    filter_upwards [h2.eventually h1, (h2.comp (neg_zero (G := ℝ) ▸ tendsto_neg 0)).eventually h1]
      with t ⟨ht, ht1, ht2⟩ ⟨hs, hs1, hs2⟩
    have h4 := congrArg (fun v : Space => v 1)
      (hfA ht hs (hi ht1 hs1 (ht2.trans ((congrArg b (hc t ▸ hF (c t)).symm).trans hs2.symm))))
    have h5 : t = -t := h4
    linarith
  obtain ⟨t, ht, ht'⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact ht' ht

/-- The local groups have order at most two off the vertices. -/
private theorem IsBifold.isDoubleAt (h : IsBifold K V) {y : Cover (𝓡 3) N} (hy : proj y ∉ V) :
    IsDoubleAt (𝓡 3) y := by
  by_cases hK : proj y ∈ K
  · obtain ⟨f, b, hfy, hf, hb, hp⟩ := h.exists_edge ⟨hK, hy⟩
    obtain ⟨⟨A, hA, hfA⟩, hm⟩ := exists_injOn hf
    obtain ⟨⟨B, hB, hbB⟩, -⟩ := exists_injOn hb
    have h1 : ∀ᶠ v in 𝓝 (0 : Space), sq v ∈ B := by
      refine contDiff_sq.continuous.continuousAt.eventually ?_
      rwa [show GaugeAnalysis.WebAtlas.sq 0 = 0 by simp [GaugeAnalysis.WebAtlas.sq]]
    refine ⟨f '' {v | sq v ∈ B ∧ proj (f v) = b (sq v)}, hfy ▸ hm ▸ image_mem_map (h1.and hp), ?_⟩
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    refine (encard_le_encard (t := {f v, f (signAct ![1, -1, -1] v)}) ?_).trans
      ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num))
    rintro _ ⟨⟨w, ⟨hw, hw'⟩, rfl⟩, hvw⟩
    obtain ⟨s, hs, rfl⟩ := (sq_eq_iff v w).1 (hbB hv hw (hv'.symm.trans (hvw.symm.trans hw')))
    obtain rfl | rfl := eq_or_eq s hs
    exacts [.inl (congrArg f (InstantonWeb.FlatModel.signAct_one v)), .inr rfl]
  · obtain ⟨⟨A, hA, hfA⟩, -⟩ := exists_injOn (h.isLocalDiffeomorphAt hK)
    exact ⟨A, hA, fun u hu => (encard_le_encard fun z hz => hfA hz.1 hu hz.2).trans
      ((encard_singleton u).le.trans one_le_two)⟩

/-- The local groups of the orbifold of a link have order at most two. -/
theorem IsBifold.isLocallyDouble (h : IsBifold K ∅) : IsLocallyDouble (𝓡 3) N := fun _ =>
  h.isDoubleAt (Set.notMem_empty _)

/-- **Orbifolds of webs** are nearly double. -/
theorem IsBifold.isNearlyDouble (h : IsBifold K V) (hV : V.Finite) : IsNearlyDouble (𝓡 3) N where
  isSharp := h.isSharp
  hasOrder y := by
    by_cases hy : proj y ∈ V
    · obtain ⟨f, b, rfl, hf, hb, hp⟩ := h.exists_vertex hy
      obtain ⟨⟨A, hA, hfA⟩, hm⟩ := exists_injOn hf
      let _ : MulAction (ℤˣ × ℤˣ) Space :=
        { smul := fun g => evenFlip g, one_smul := evenFlip_one, mul_smul := evenFlip_mul }
      have : ContinuousConstSMul (ℤˣ × ℤˣ) Space := ⟨fun g => (evenFlip g).continuous⟩
      refine (hasOrderAt_card (G := ℤˣ × ℤˣ) (fun g => map_zero (evenFlip g)) hm
        (inter_mem hA hp) (hfA.mono inter_subset_left) fun v hv w hw => ?_).of_dvd (by simp)
      rw [show proj (f v) = b (vertexMap v) from hv.2, show proj (f w) = b (vertexMap w) from hw.2,
        hb.isOpenEmbedding.injective.eq_iff]
      exact vertexMap_eq_iff_exists_evenFlip
    · exact (hasOrderAt_two_iff.2 (h.isDoubleAt hy)).of_dvd (by norm_num)
  exists_finite := ⟨V, hV, fun _ => h.isDoubleAt⟩

end FurtherProofs.WebHomology
