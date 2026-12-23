/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SmoothMaps.Derivatives
import Canon.Lemmas.KTheory.SmoothMaps.Projections
import Canon.Lemmas.KTheory.SmoothMaps.TangentBundle
import Canon.Lemmas.KTheory.SmoothMaps.Tubes

/-!
# Logarithms near the graph of a map to a manifold

## Main results

* `KTheory.SmoothMaps.exists_graphLogarithm`: the logarithm given by an embedding of the manifold.
-/

noncomputable section

open Bundle Filter Function Module Set Topology Manifold
open scoped ContDiff RealInnerProductSpace

namespace KTheory.SmoothMaps

section domain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A property of triples that holds near the points `(x, f x, f x)` holds for all `(x, y, y')` with
`(x, y)` and `(x, y')` in a neighbourhood of the graph of `f`. -/
theorem exists_isOpen_graph [CompactSpace X] [RegularSpace X] {f : X → Y} (hf : Continuous f)
    {P : X → Y → Y → Prop} (hP : ∀ x, ∀ᶠ p : X × Y × Y in 𝓝 (x, f x, f x), P p.1 p.2.1 p.2.2) :
    ∃ D : Set (X × Y), IsOpen D ∧ (∀ x, (x, f x) ∈ D) ∧
      ∀ x y y', (x, y) ∈ D → (x, y') ∈ D → P x y y' := by
  have key := isCompact_univ.induction_on (s := (univ : Set X))
    (p := fun s => ∃ D : Set (X × Y), IsOpen D ∧ (∀ x, (x, f x) ∈ D) ∧
      ∀ x ∈ s, ∀ y y', (x, y) ∈ D → (x, y') ∈ D → P x y y')
    ⟨univ, isOpen_univ, fun _ => trivial, fun _ h => h.elim⟩
    (fun s t hst ⟨D, h1, h2, h3⟩ => ⟨D, h1, h2, fun x hx => h3 x (hst hx)⟩)
    (fun s t ⟨D, h1, h2, h3⟩ ⟨D', h1', h2', h3'⟩ => ⟨D ∩ D', h1.inter h1', fun x => ⟨h2 x, h2' x⟩,
      fun x hx y y' h h' => hx.elim (fun hx => h3 x hx y y' h.1 h'.1)
        fun hx => h3' x hx y y' h.2 h'.2⟩) fun x _ => ?_
  · exact key.imp fun D hD => ⟨hD.1, hD.2.1, fun x => hD.2.2 x trivial⟩
  rw [nhdsWithin_univ]
  have h1 := hP x
  rw [nhds_prod_eq, nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨p, hp, q, hq, h⟩ := h1
  obtain ⟨r, hr, r', hr', h'⟩ := eventually_prod_iff.1 hq
  obtain ⟨B, hB, hBo, hxB⟩ := mem_nhds_iff.1 (hr.and hr')
  obtain ⟨C, hC, hCc, hCA⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hp (hf.continuousAt.preimage_mem_nhds (hBo.mem_nhds hxB)))
  refine ⟨C, hC, {z | z.1 ∈ C → z.2 ∈ B}, ?_, fun y hy => (hCA hy).2, fun y hy z z' hz hz' => ?_⟩
  · have : {z : X × Y | z.1 ∈ C → z.2 ∈ B} = (Prod.fst ⁻¹' C)ᶜ ∪ Prod.snd ⁻¹' B := by
      ext z
      simp [imp_iff_not_or]
    rw [this]
    exact (hCc.preimage continuous_fst).isOpen_compl.union (hBo.preimage continuous_snd)
  · exact h (hCA hy).1 (h' (hB (hz hy)).1 (hB (hz' hy)).2)

/-- The points of an open set whose translates all lie in it form an open set. -/
theorem isOpen_forall_smul_mem {G Z : Type*} [TopologicalSpace G] [CompactSpace G] [SMul G Z]
    [TopologicalSpace Z] [ContinuousSMul G Z] {D : Set Z} (hD : IsOpen D) :
    IsOpen {z | ∀ g : G, g • z ∈ D} := by
  have h := isClosedMap_snd_of_compactSpace (X := G) _
    (hD.isClosed_compl.preimage (continuous_smul (M := G) (X := Z)))
  convert h.isOpen_compl using 1
  ext z
  simp

end domain

open EquivariantVectorBundle

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {m : ℕ} {G X Y W : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [ChartedSpace H' G] [IsManifold I' 1 G]
  [TopologicalSpace X] [CompactSpace X] [RegularSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  [MulAction G Y] [ContinuousSMul G Y] [ContMDiffSMul I' (𝓡 m) 1 G Y] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [CompleteSpace W] [MulAction G W] {j : Y → W}

/-- **The logarithm** near the graph of a map to a manifold that is embedded in a space with an
isometric action near the image of the map. -/
theorem exists_graphLogarithm (f : EquivariantMap G X Y)
    (hW : ∀ g : G, ∃ L : W →ₗᵢ[ℝ] W, ∀ w, L w = g • w) (hj : ContMDiff (𝓡 m) 𝓘(ℝ, W) 1 j)
    (hg : ∀ (g : G) (y), j (g • y) = g • j y)
    (hd : ∀ x, Injective (mvfderiv (𝓡 m) j (f.1 x))) :
    Nonempty (((tangent I' (𝓡 m) G Y).pullback f).GraphLogarithm f) := by
  let D := (tangent I' (𝓡 m) G Y).pullbackMap f (derivative I' (𝓡 m) hj hW hg)
  have hDi (v w : ((tangent I' (𝓡 m) G Y).pullback f).Total) (hv : v.1 = w.1)
      (h : D.1 v = D.1 w) : v = w := by
    obtain ⟨x, v⟩ := v
    obtain ⟨y, w⟩ := w
    obtain rfl : x = y := hv
    exact congrArg (TotalSpace.mk x) (hd x h)
  obtain ⟨P, hP, hPD⟩ := exists_projection _ D
    (fun x => ⟨(mvfderiv (𝓡 m) j (f.1 x)).toLinearMap, fun _ => rfl⟩) hDi fun g v w => by
      obtain ⟨L, hL⟩ := hW g
      simp only [← hL, map_sub, L.inner_map_map, and_self]
  have hsub (g : G) (v w : W) : g • (v - w) = g • v - g • w := by
    obtain ⟨L, hL⟩ := hW g
    simp only [← hL, map_sub]
  obtain ⟨U, hU, hfU, hUi⟩ := exists_isOpen_graph f.1.continuous (P := fun x y y' =>
    (∀ ξ : TangentSpace (𝓡 m) (f.1 x), ⟪j y - j y', mvfderiv (𝓡 m) j (f.1 x) ξ⟫ = 0) → y = y')
    fun x => by
      have h := eventually_exists_mfderiv (hj (f.1 x)) (hd x) (ε := 1 / 2) (by norm_num)
      have hc : ContinuousAt (fun p : X × Y × Y => (f.1 p.1, p.2)) (x, f.1 x, f.1 x) := by fun_prop
      filter_upwards [hc.eventually h] with p hp h0
      obtain ⟨h1, ξ, hξ⟩ := hp
      refine h1 (sub_eq_zero.1 (norm_eq_zero.1 ?_))
      have h2 := norm_sub_sq_real (j p.2.1 - j p.2.2) (mvfderiv (𝓡 m) j (f.1 p.1) ξ)
      rw [h0 ξ] at h2
      nlinarith [norm_nonneg (j p.2.1 - j p.2.2), sq_nonneg ‖mvfderiv (𝓡 m) j (f.1 p.1) ξ‖,
        norm_nonneg (j p.2.1 - j p.2.2 - mvfderiv (𝓡 m) j (f.1 p.1) ξ)]
  exact ⟨{ domain := {q | ∀ g : G, g • q ∈ U}
           isOpen_domain := isOpen_forall_smul_mem hU
           mem_domain := fun x g => by
            have := hfU (g • x)
            rwa [f.2] at this
           smul_mem_domain := fun g x y h g' => by
            have := h (g' * g)
            rwa [mul_smul] at this
           log := fun x y => P.1 (x, j y - j (f.1 x))
           log_proj := fun x y => hP _
           continuous_log := P.1.continuous.comp (continuous_fst.prodMk
            ((hj.continuous.comp continuous_snd).sub
              (hj.continuous.comp (f.1.continuous.comp continuous_fst))))
           log_smul := fun g x y => by
            rw [hg, f.2, hg, ← hsub]
            exact P.2 g (x, j y - j (f.1 x))
           log_self := fun x => by
            rw [sub_self]
            refine hDi _ _ (hP _) ?_
            have h := hPD (x, 0) (P.1 (x, 0)) (hP _)
            rw [zero_sub, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at h
            exact h.trans (map_zero (mvfderiv (𝓡 m) j (f.1 x))).symm
           eq_of_log_eq := fun {x y y'} h h' e => by
            refine hUi x y y' (by simpa using h 1) (by simpa using h' 1) fun ξ => ?_
            have h1 := hPD (x, j y - j (f.1 x)) ⟨x, ξ⟩ rfl
            have h2 := hPD (x, j y' - j (f.1 x)) ⟨x, ξ⟩ rfl
            rw [← e] at h2
            have h3 := sub_eq_zero.2 (h1.trans h2.symm)
            rw [← inner_sub_left, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h3
            exact h3 }⟩

end KTheory.SmoothMaps
