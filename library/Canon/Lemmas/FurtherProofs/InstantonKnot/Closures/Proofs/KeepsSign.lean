/-
The gluing map of a regluing preserves orientation.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CollarSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing

/-!
# Regluing oriented manifolds

An oriented 3-manifold is cut along a surface and glued again.  If the bijection of the two
manifolds keeps orientation at one point of each side of the surface, the gluing map preserves the
orientation of the surface.  No map is smooth; signs are local degrees.

## Main definition

* `InstantonKnot.KeepsSignAt o o' g y`: the map `g` keeps the local signs of maps to the point `y`.

## Main results

* `InstantonKnot.KeepsSignAt.of_isPreconnected`: this spreads over connected open sets.
* `InstantonKnot.IsReglued.homeomorphPreserves`: the gluing map preserves orientation.
-/

open Set Topology Filter Module Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Manifold

section

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The map `g` keeps the local signs of the injective maps of an open set to the point `y`. -/
def KeepsSignAt (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M') (g : M → M')
    (y : M) : Prop :=
  ∀ f U w b, IsOpen U → ContinuousOn f U → InjOn f U → w ∈ U → f w = y →
    o.HasLocalSign f w b → o'.HasLocalSign (g ∘ f) w b

variable {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {g : M → M'} {A : Set M}

/-- A map that preserves orientation at an interior point, and is continuous near it, keeps local
signs. -/
theorem hasLocalSign_comp {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} {s : ℤ}
    (hf : ContinuousAt f y) (hx : I.IsInteriorPoint (f y))
    (hc : ∀ᶠ x in 𝓝 (f y), ContinuousAt g x) (hd : MDifferentiableAt I I' g (f y))
    (hg : o.PreservesAt o' g (f y)) (hs : o.HasLocalSign f y s) :
    o'.HasLocalSign (g ∘ f) y s := by
  refine hs.comp_differentiable hf hx hd ?_ hg
  have ht : (extChartAt I (f y)).target ∈ 𝓝 (extChartAt I (f y) (f y)) :=
    mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)
  have hl : Tendsto (extChartAt I (f y)).symm (𝓝 (extChartAt I (f y) (f y))) (𝓝 (f y)) := by
    have := continuousAt_extChartAt_symm (I := I) (f y)
    rwa [ContinuousAt, extChartAt_to_inv] at this
  filter_upwards [eventually_mem_nhds_iff.2 ht, hl.eventually (hc.and
    (hc.self_of_nhds.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (g (f y)))))]
    with w h1 h2
  exact ContinuousAt.comp (g := extChartAt I' (g (f y))) (f := g ∘ (extChartAt I (f y)).symm)
    ((continuousOn_extChartAt _).continuousAt ((isOpen_extChartAt_source _).mem_nhds h2.2))
    (h2.1.comp ((continuousOn_extChartAt_symm _).continuousAt h1))

/-- A map that is continuous near an interior point and preserves orientation there keeps signs. -/
theorem keepsSignAt_of_preservesAt {y : M} (hy : I.IsInteriorPoint y)
    (hc : ∀ᶠ x in 𝓝 y, ContinuousAt g x) (hd : MDifferentiableAt I I' g y)
    (hg : o.PreservesAt o' g y) : KeepsSignAt o o' g y := by
  rintro f U w b hU hf - hw rfl hb
  exact hasLocalSign_comp (hf.continuousAt (hU.mem_nhds hw)) hy hc hd hg hb

/-- An injective continuous map multiplies the local signs at a point by a sign. -/
theorem exists_signAt [I.Boundaryless] (hn : 2 ≤ n) (hA : IsOpen A) (hg : ContinuousOn g A)
    (hgi : InjOn g A) {y : M} (hy : y ∈ A) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ f U w b, IsOpen U → ContinuousOn f U → InjOn f U → w ∈ U →
      f w = y → o.HasLocalSign f w b → o'.HasLocalSign (g ∘ f) w (b * c) := by
  set ψ := extChartAt I y
  have hψ : ContinuousOn ψ.symm ψ.target := continuousOn_extChartAt_symm y
  have hT : IsOpen (ψ.target ∩ ψ.symm ⁻¹' A) :=
    hψ.isOpen_inter_preimage (isOpen_extChartAt_target y) hA
  have hyT : ψ y ∈ ψ.target ∩ ψ.symm ⁻¹' A := ⟨mem_extChartAt_target y, by
    rwa [mem_preimage, ψ.left_inv (mem_extChartAt_source y)]⟩
  obtain ⟨a, ha⟩ := Orientation.exists_hasLocalSign hn o hT (hψ.mono inter_subset_left)
    (ψ.symm.injOn.mono inter_subset_left) hyT
  obtain ⟨a', ha'⟩ := Orientation.exists_hasLocalSign hn o' hT
    (hg.comp (hψ.mono inter_subset_left) fun _ h => h.2)
    (hgi.comp (ψ.symm.injOn.mono inter_subset_left) fun _ h => h.2) hyT
  refine ⟨a * a', ?_, fun f U w b hU hf hfi hw hfw hb => ?_⟩
  · rcases ha.eq_one_or_neg_one with rfl | rfl <;> rcases ha'.eq_one_or_neg_one with rfl | rfl <;>
      norm_num
  have hb' := hb
  obtain ⟨L, -, hL⟩ := hb
  rw [hfw] at hL
  obtain ⟨d, hd⟩ := exists_linearSign L
  let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := L.toContinuousLinearEquiv
  have hB : ∀ z, B (L.symm z) = z := L.apply_symm_apply
  have hev : ∀ᶠ z in 𝓝 w, ψ.symm (B (L.symm (ψ (f z)))) = f z := by
    have hc := (hf.continuousAt (hU.mem_nhds hw)).tendsto
    rw [hfw] at hc
    filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := I) y)] with z hz
    rw [hB]
    exact ψ.left_inv hz
  have h1 : b = d * a := hb'.unique hU hf hfi hw
    (hasLocalSign_of_factor B hd hL (by rwa [hfw, hB]) hev)
  have h2 : o'.HasLocalSign (g ∘ f) w (d * a') :=
    hasLocalSign_of_factor B hd hL (by rwa [hfw, hB]) (hev.mono fun z hz => congrArg g hz)
  have ha2 : a * a = 1 := by rcases ha.eq_one_or_neg_one with rfl | rfl <;> norm_num
  rwa [h1, show d * a * (a * a') = d * a' by linear_combination d * a' * ha2]

/-- Each point of an open set has an injective parameter there, which has a sign. -/
theorem exists_parameter [I.Boundaryless] (hn : 2 ≤ n) (o : Manifold.Orientation I M)
    (hA : IsOpen A) {y : M} (hy : y ∈ A) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → M) (U : Set (EuclideanSpace ℝ (Fin n)))
      (w : EuclideanSpace ℝ (Fin n)) (b : ℤ), IsOpen U ∧ ContinuousOn f U ∧ InjOn f U ∧
        MapsTo f U A ∧ w ∈ U ∧ f w = y ∧ 𝓝 y ≤ map f (𝓝 w) ∧ o.HasLocalSign f w b := by
  set ψ := extChartAt I y
  have hψ : ContinuousOn ψ.symm ψ.target := continuousOn_extChartAt_symm y
  have hT : IsOpen (ψ.target ∩ ψ.symm ⁻¹' A) :=
    hψ.isOpen_inter_preimage (isOpen_extChartAt_target y) hA
  have hyT : ψ y ∈ ψ.target ∩ ψ.symm ⁻¹' A := ⟨mem_extChartAt_target y, by
    rwa [mem_preimage, ψ.left_inv (mem_extChartAt_source y)]⟩
  obtain ⟨b, hb⟩ := Orientation.exists_hasLocalSign hn o hT (hψ.mono inter_subset_left)
    (ψ.symm.injOn.mono inter_subset_left) hyT
  refine ⟨ψ.symm, _, ψ y, b, hT, hψ.mono inter_subset_left, ψ.symm.injOn.mono inter_subset_left,
    fun _ h => h.2, hyT, ψ.left_inv (mem_extChartAt_source y), fun s hs => ?_, hb⟩
  filter_upwards [(continuousAt_extChartAt y).preimage_mem_nhds hs,
    extChartAt_source_mem_nhds (I := I) y] with z h1 h2
  have h3 : ψ.symm (ψ z) ∈ s := h1
  rwa [ψ.left_inv h2] at h3

/-- **An injective continuous map keeps local signs everywhere on a connected open set or nowhere on
it.** -/
theorem KeepsSignAt.of_isPreconnected [I.Boundaryless] (hn : 2 ≤ n) (hA : IsOpen A)
    (hAc : IsPreconnected A) (hg : ContinuousOn g A) (hgi : InjOn g A) {y z : M} (hy : y ∈ A)
    (h : KeepsSignAt o o' g y) (hz : z ∈ A) : KeepsSignAt o o' g z := by
  choose! c hc1 hc using fun (y : M) (hy : y ∈ A) =>
    exists_signAt (o := o) (o' := o') hn hA hg hgi hy
  have hcont : ContinuousOn c A := fun y hy => by
    obtain ⟨f, U, w, b, hU, hf, hfi, hfA, hw, hfw, hle, hb⟩ := exists_parameter hn o hA hy
    have h1 := hc y hy f U w b hU hf hfi hw hfw hb
    have hgf : ContinuousOn (g ∘ f) U := hg.comp hf hfA
    have hgfi : InjOn (g ∘ f) U := hgi.comp hfi hfA
    have h2 : ∀ᶠ w' in 𝓝 w, c y = c (f w') := by
      filter_upwards [hU.mem_nhds hw, hb.eventually hU hf hfi hw, h1.eventually hU hgf hgfi hw]
        with w' hw' h2 h3
      have h4 := (hc (f w') (hfA hw') f U w' b hU hf hfi hw' rfl h2).unique hU hgf hgfi hw' h3
      rcases hb.eq_one_or_neg_one with rfl | rfl <;> linarith
    exact (continuousAt_const.congr (f := fun _ => c y) (hle h2)).continuousWithinAt
  obtain ⟨f, U, w, b, hU, hf, hfi, hfA, hw, hfw, -, hb⟩ := exists_parameter hn o hA hy
  have h1 : c z = 1 := by
    have h2 := (hc y hy f U w b hU hf hfi hw hfw hb).unique hU (hg.comp hf hfA) (hgi.comp hfi hfA)
      hw (h f U w b hU hf hfi hw hfw hb)
    rw [hAc.constant hcont hz hy]
    rcases hb.eq_one_or_neg_one with rfl | rfl <;> linarith
  intro f U w b hU hf hfi hw hfw hb
  simpa [h1] using hc z hz f U w b hU hf hfi hw hfw hb

end

variable {S Y Z H H' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [ConnectedSpace S] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I 1 Y] [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold I' 1 Z]
  {oY : Manifold.Orientation I Y} {oZ : Manifold.Orientation I' Z} {u : S × ℝ → Y} {v : S × ℝ → Z}
  {φ : S ≃ₜ S} {Ψ : Y ≃ Z}

/-- **The gluing map preserves orientation**, if the bijection of the manifolds keeps it at a point
of each side of the surface. -/
theorem IsReglued.homeomorphPreserves (oS : Manifold.Orientation (𝓡 2) S) (h : IsReglued u v φ Ψ)
    (hneg : ∃ p, ∃ t < 0, KeepsSignAt oY oZ Ψ (u (p, t)))
    (hpos : ∃ p, ∃ t > 0, KeepsSignAt oY oZ Ψ (u (p, t))) : oS.HomeomorphPreserves oS φ := by
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hu := h.isOpenEmbedding_source
  have hv := h.isOpenEmbedding_target
  obtain ⟨a, -, ha⟩ := exists_collarSign (L := L) oS oY hu.continuous hu.injective
  have key : ∀ (V : S × ℝ → Z) (c : ℤ), Continuous V → Injective V →
      (∀ κ U w t s, IsOpen U → ContinuousOn κ U → InjOn κ U → w ∈ U →
        oS.HasLocalSign κ w s → oZ.HasLocalSign (readIn L V κ) (L.symm (w, t)) (s * c)) →
      ∀ p t, KeepsSignAt oY oZ Ψ (u (p, t)) → (∀ᶠ q in 𝓝 (p, t), Ψ (u q) = V q) → a = c := by
    intro V c hV hVi hc p t hk hev
    obtain ⟨κ, U, w, b, hU, hκ, hκi, -, hw, hwp, -, hb⟩ :=
      exists_parameter le_rfl oS isOpen_univ (mem_univ p)
    have hm : L.symm (w, t) ∈ L ⁻¹' (U ×ˢ univ) := by
      rw [mem_preimage, L.apply_symm_apply]
      exact ⟨hw, trivial⟩
    have h1 := hk (readIn L u κ) _ _ _ (isOpen_preimage_prod hU)
      (continuousOn_readIn hu.continuous hκ) (injOn_readIn hu.injective hκi) hm
      (by simp [readIn, hwp]) (ha κ U w t b hU hκ hκi hw hb)
    have hl : Tendsto (fun z => (κ (L z).1, (L z).2)) (𝓝 (L.symm (w, t))) (𝓝 (p, t)) := by
      have h2 : ContinuousAt (fun z => (κ (L z).1, (L z).2)) (L.symm (w, t)) :=
        (continuousOn_readIn (V := id) continuous_id hκ).continuousAt
          ((isOpen_preimage_prod hU).mem_nhds hm)
      simpa [ContinuousAt, hwp] using h2
    have h2 := (h1.congr (g := readIn L V κ) (hl.eventually hev)).unique
      (isOpen_preimage_prod hU) (continuousOn_readIn hV hκ) (injOn_readIn hVi hκi) hm
      (hc κ U w t b hU hκ hκi hw hb)
    rcases hb.eq_one_or_neg_one with rfl | rfl <;> linarith
  let V : S × ℝ → Z := fun q => v (φ q.1, q.2)
  have hV : Continuous V := hv.continuous.comp (by fun_prop)
  have hVi : Injective V := fun q q' hq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hv.injective hq)
    exact Prod.ext (φ.injective h1) h2
  obtain ⟨c, hc1, hc⟩ := exists_collarSign (L := L) oS oZ hv.continuous hv.injective
  obtain ⟨c', -, hc'⟩ := exists_collarSign (L := L) oS oZ hV hVi
  have hac : a = c := by
    obtain ⟨p, t, ht, hk⟩ := hneg
    refine key v c hv.continuous hv.injective hc p t hk ?_
    filter_upwards [continuous_snd.continuousAt.eventually_lt_const (show (p, t).2 < 0 from ht)]
      with q hq using h.apply_of_nonpos q.1 q.2 hq.le
  have hac' : a = c' := by
    obtain ⟨p, t, ht, hk⟩ := hpos
    refine key V c' hV hVi hc' p t hk ?_
    filter_upwards [continuous_snd.continuousAt.eventually_const_lt (show 0 < (p, t).2 from ht)]
      with q hq using h.apply_of_pos q.1 q.2 hq
  refine (oS.homeomorphPreserves_or_neg oS φ).resolve_right fun hφ => ?_
  obtain ⟨p⟩ : Nonempty S := inferInstance
  obtain ⟨κ, U, w, b, hU, hκ, hκi, -, hw, -, -, hb⟩ :=
    exists_parameter le_rfl oS isOpen_univ (mem_univ p)
  have h1 := (hb.comp_homeomorphPreserves (hκ.continuousAt (hU.mem_nhds hw))
    BoundarylessManifold.isInteriorPoint hφ).neg
  rw [show -(-oS) = oS from Orientation.ext fun x => _root_.neg_neg
    (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) _ from oS.toFun x)] at h1
  have h2 := (hc (φ ∘ κ) U w 0 (-b) hU (φ.continuous.comp_continuousOn hκ)
    (φ.injective.comp_injOn hκi) hw h1).unique (isOpen_preimage_prod hU) (continuousOn_readIn hV hκ)
      (injOn_readIn hVi hκi) (by rw [mem_preimage, L.apply_symm_apply]; exact ⟨hw, trivial⟩)
        (hc' κ U w 0 b hU hκ hκi hw hb)
  rw [← hac', hac] at h2
  rcases hb.eq_one_or_neg_one with rfl | rfl <;> rcases hc1 with rfl | rfl <;> norm_num at h2

/-- **The gluing map preserves orientation**, if the surface does not separate the manifold and the
bijection of the manifolds keeps orientation at one point. -/
theorem IsReglued.homeomorphPreserves_of_isPreconnected [I.Boundaryless] [CompactSpace S]
    [T2Space Y] (oS : Manifold.Orientation (𝓡 2) S) (h : IsReglued u v φ Ψ)
    (hc : IsPreconnected (range fun p => u (p, 0))ᶜ) {y : Y} (hy : y ∉ range fun p => u (p, 0))
    (hk : KeepsSignAt oY oZ Ψ y) : oS.HomeomorphPreserves oS φ := by
  have hu := h.isOpenEmbedding_source
  have ho : IsOpen (range fun p => u (p, 0))ᶜ :=
    (isCompact_range (hu.continuous.comp (by fun_prop))).isClosed.isOpen_compl
  obtain ⟨p⟩ : Nonempty S := inferInstance
  have key : ∀ t ≠ 0, KeepsSignAt oY oZ Ψ (u (p, t)) := fun t ht =>
    hk.of_isPreconnected (by norm_num) ho hc (fun z hz => (h.continuousAt z hz).continuousWithinAt)
      Ψ.injective.injOn hy fun ⟨p', hp'⟩ => ht (Prod.mk.inj (hu.injective hp')).2.symm
  exact h.homeomorphPreserves oS ⟨p, -1, by norm_num, key _ (by norm_num)⟩
    ⟨p, 1, by norm_num, key _ (by norm_num)⟩

end FurtherProofs.InstantonKnot
