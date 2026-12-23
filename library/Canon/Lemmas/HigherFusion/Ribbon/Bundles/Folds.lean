import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Maps
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.MapsInCharts

/-!
# Folds

A map of families of manifolds with walls is a fold at a point if in suitable coordinates it keeps
the first two coordinates, and if the side of the wall on which the image of a point lies depends
only on the side on which this point lies.  Composites of folds are folds, and off the walls every
framed map is one.

## Main definitions

* `HigherFusion.FramedFamily.IsCoordinatesAt`: coordinates near a point, over a set of parameters.
* `HigherFusion.FramedFamily.IsFoldAt`: the folds.

## Main results

* `HigherFusion.FramedFamily.IsFramedMap.exists_coordinates_eq`: off the walls framed maps keep all
  coordinates.
* `HigherFusion.FramedFamily.IsFoldAt.comp`: composites of folds are folds.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.FramedFamily

variable {Q Q' Q'' : ParameterSpace} {W : FramedFamily Q} {W' : FramedFamily Q'}
  {W'' : FramedFamily Q''} {ρ : Q.Point → Q'.Point} {ρ' : Q'.Point → Q''.Point} {B C : Set Q.Point}
  {C' : Set Q'.Point} {C'' : Set Q''.Point} {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
  {g : Q'.Points W'.dim → Fin W''.dim → ℝ}

/-- Coordinates of the family `W` near its point `w`, over the set `C` of parameters, in which this
point has height zero. -/
structure IsCoordinatesAt (W : FramedFamily Q) (C : Set Q.Point) (w : Q.Points W.dim)
    (m : Set ℝ × Set ℝ) (φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ)
    (κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ) : Prop where
  mem_wallModels : m ∈ wallModels
  contDiffAt : ∀ᶠ v in 𝓝 (Q.toVec w), ContDiffAt ℝ ∞ φ v
  contDiffAt_symm : ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), ContDiffAt ℝ ∞ κ y
  left_inv : ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), φ (κ y, y.2) = y.1
  height : φ (Q.toVec w) 2 = 0
  mem_space : ∀ᶠ z in 𝓝 w, z.2 ∈ C → (z ∈ W.space ↔
    φ (Q.toVec z) 2 ∈ m.1 ∧ κ (φ (Q.toVec z), Q.vec z.2) = z.1)
  mem_wall : ∀ᶠ z in 𝓝 w, z.2 ∈ C → z ∈ W.space → (z ∈ W.wall ↔ φ (Q.toVec z) 2 ∈ m.2)

variable {w : Q.Points W.dim} {m : Set ℝ × Set ℝ} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- Near a height that is not that of the wall a standard manifold has no boundary and no wall. -/
theorem eventually_mem_wallModels (hm : m ∈ wallModels) {t : ℝ} (ht : t ∈ m.1) (ht' : t ∉ m.2) :
    ∀ᶠ s in 𝓝 t, s ∈ m.1 ∧ s ∉ m.2 := by
  simp only [wallModels, mem_insert_iff, mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · simp
  · exact (eventually_ne_nhds ht').mono fun s hs => ⟨mem_univ _, hs⟩
  · exact (eventually_gt_nhds (lt_of_le_of_ne ht (Ne.symm ht'))).mono fun s hs =>
      ⟨le_of_lt hs, ne_of_gt hs⟩
  · exact (eventually_lt_nhds (lt_of_le_of_ne ht ht')).mono fun s hs => ⟨le_of_lt hs, ne_of_lt hs⟩
  · exact absurd ht ht'

/-- Families of manifolds have coordinates near every point. -/
theorem IsManifold.exists_isCoordinatesAt (hW : W.IsManifold B) (hC : C ⊆ B) (hw : w ∈ W.space) :
    ∃ m φ κ, W.IsCoordinatesAt C w m φ κ := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  have hm := (h.mem_space.self_of_nhds.1 hw).2.1
  by_cases hwW : φ (Q.toVec w) 2 ∈ m.2
  · have h0 : φ (Q.toVec w) 2 = 0 := by
      have := h.mem_wallModels
      simp only [wallModels, mem_insert_iff, mem_singleton_iff] at this
      rcases this with rfl | rfl | rfl | rfl | rfl
      exacts [hwW.elim, hwW, hwW, hwW, hwW]
    exact ⟨m, φ, κ, h.mem_wallModels, h.contDiffAt, h.contDiffAt_symm, h.left_inv, h0,
      h.mem_space.mono fun z hz hzC => hz.trans (and_iff_right (hC hzC)),
      h.mem_wall.mono fun z hz _ hzW => hz.trans (and_iff_right hzW)⟩
  · let c : Fin 3 → ℝ := Pi.single 2 (φ (Q.toVec w) 2)
    have hc : Tendsto (fun y : (Fin 3 → ℝ) × Q.Vec => (y.1 + c, y.2))
        (𝓝 (φ (Q.toVec w) - c, Q.vec w.2)) (𝓝 (φ (Q.toVec w), Q.vec w.2)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hφ : Tendsto (fun z => φ (Q.toVec z) 2) (𝓝 w) (𝓝 (φ (Q.toVec w) 2)) :=
      ((continuous_apply 2).tendsto _).comp
        (h.contDiffAt.self_of_nhds.continuousAt.tendsto.comp (Q.continuous_toVec.tendsto w))
    have hm' := hφ.eventually (eventually_mem_wallModels h.mem_wallModels hm hwW)
    refine ⟨(univ, ∅), fun v => φ v - c, fun y => κ (y.1 + c, y.2), by simp [wallModels],
      h.contDiffAt.mono fun v hv => hv.sub contDiffAt_const,
      (hc.eventually h.contDiffAt_symm).mono fun y hy =>
        hy.comp (f := fun y : (Fin 3 → ℝ) × Q.Vec => (y.1 + c, y.2)) y (by fun_prop),
      (hc.eventually h.left_inv).mono fun y hy => ?_, by simp [c], ?_, ?_⟩
    · exact sub_eq_of_eq_add hy
    · filter_upwards [h.mem_space, hm'] with z h1 h2 hzC
      simp only [sub_add_cancel, mem_univ, true_and]
      exact h1.trans ⟨fun h => h.2.2, fun h => ⟨hC hzC, h2.1, h⟩⟩
    · filter_upwards [h.mem_wall, hm'] with z h1 h2 hzC hz
      exact iff_of_false (fun h => h2.2 (h1.1 h).2) fun h => h

/-- Coordinates are the charts of the part of the family over the set of parameters in which the
point has height zero. -/
theorem isCoordinatesAt_iff (hW : W.wall ⊆ W.space) : W.IsCoordinatesAt C w m φ κ ↔
    (W.inter {z | z.2 ∈ C}).IsChartAt C w m φ κ ∧ φ (Q.toVec w) 2 = 0 := by
  have h1 {z : Q.Points W.dim} {p : Prop} :
      (z.2 ∈ C → (z ∈ W.space ↔ p)) ↔ (z ∈ W.space ∩ {z | z.2 ∈ C} ↔ z.2 ∈ C ∧ p) := by
    refine ⟨fun h => and_comm.trans (and_congr_right h), fun h hz => ?_⟩
    exact (and_iff_left hz).symm.trans (h.trans (and_iff_right hz))
  have h2 {z : Q.Points W.dim} {p : Prop} : (z.2 ∈ C → z ∈ W.space → (z ∈ W.wall ↔ p)) ↔
      (z ∈ W.wall ∩ {z | z.2 ∈ C} ↔ z ∈ W.space ∩ {z | z.2 ∈ C} ∧ p) :=
    ⟨fun h => ⟨fun hz => ⟨⟨hW hz.1, hz.2⟩, (h hz.2 (hW hz.1)).1 hz.1⟩,
      fun hz => ⟨(h hz.1.2 hz.1.1).2 hz.2, hz.1.2⟩⟩, fun h hz hz' =>
        ⟨fun hw => (h.1 ⟨hw, hz⟩).2, fun hp => (h.2 ⟨⟨hz', hz⟩, hp⟩).1⟩⟩
  refine ⟨fun h => ⟨⟨h.mem_wallModels, h.contDiffAt, h.contDiffAt_symm, h.left_inv,
    h.mem_space.mono fun _ => h1.1, h.mem_wall.mono fun _ => h2.1⟩, h.height⟩, fun ⟨h, h0⟩ => ?_⟩
  exact ⟨h.mem_wallModels, h.contDiffAt, h.contDiffAt_symm, h.left_inv, h0,
    h.mem_space.mono fun _ => h1.2, h.mem_wall.mono fun _ => h2.2⟩

namespace IsCoordinatesAt

/-- Coordinates are a chart of the part of the family over the set of parameters. -/
theorem isChartAt (h : W.IsCoordinatesAt C w m φ κ) (hW : W.wall ⊆ W.space) :
    (W.inter {z | z.2 ∈ C}).IsChartAt C w m φ κ :=
  ((isCoordinatesAt_iff hW).1 h).1

/-- The parametrisation at the coordinates of the point. -/
theorem symm_apply (h : W.IsCoordinatesAt C w m φ κ) (hw : w ∈ W.space) (hwC : w.2 ∈ C) :
    κ (φ (Q.toVec w), Q.vec w.2) = w.1 :=
  ((h.mem_space.self_of_nhds hwC).1 hw).2

/-- The derivative of the coordinates is a left inverse of that of the parametrisation. -/
theorem fderiv_fderiv (h : W.IsCoordinatesAt C w m φ κ) (hw : w ∈ W.space) (hwC : w.2 ∈ C)
    (v : Fin 3 → ℝ) :
    fderiv ℝ φ (Q.toVec w) (fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2) (v, 0), 0) = v := by
  have hκ := h.symm_apply hw hwC
  have hK : HasFDerivAt (fun q => κ (q, Q.vec w.2)) _ (φ (Q.toVec w)) :=
    (h.contDiffAt_symm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun q => (q, Q.vec w.2)) _ (hasFDerivAt_prodMk_left _ _)
  have hG : HasFDerivAt (fun y => φ (y, Q.vec w.2)) _ w.1 :=
    (h.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun y => (y, Q.vec w.2)) w.1 (hasFDerivAt_prodMk_left _ _)
  have hGK : HasFDerivAt (fun q => φ (κ (q, Q.vec w.2), Q.vec w.2)) _ (φ (Q.toVec w)) :=
    HasFDerivAt.comp _ (g := fun y => φ (y, Q.vec w.2)) (hκ.symm ▸ hG) hK
  exact DFunLike.congr_fun (hGK.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
    ((Continuous.prodMk_left (Q.vec w.2)).continuousAt.eventually h.left_inv))) v

/-- Near a point off the walls a manifold has no boundary. -/
theorem eq_of_notMem_wall (h : W.IsCoordinatesAt C w m φ κ) (hw : w ∈ W.space) (hwC : w.2 ∈ C)
    (hwW : w ∉ W.wall) : m = (univ, ∅) := by
  have h1 := ((h.mem_space.self_of_nhds hwC).1 hw).1
  have h2 := mt (h.mem_wall.self_of_nhds hwC hw).2 hwW
  rw [h.height] at h1 h2
  have := h.mem_wallModels
  simp only [wallModels, mem_insert_iff, mem_singleton_iff] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  exacts [rfl, (h2 rfl).elim, (h2 rfl).elim, (h2 rfl).elim, (h2 rfl).elim]

/-- The coordinates of a point and its parameter are continuous. -/
theorem continuousAt (h : W.IsCoordinatesAt C w m φ κ) :
    ContinuousAt (fun z : Q.Points W.dim => (φ (Q.toVec z), Q.vec z.2)) w :=
  (h.contDiffAt.self_of_nhds.continuousAt.comp Q.continuous_toVec.continuousAt).prodMk
    (Q.continuous_vec.comp' continuous_snd).continuousAt

end IsCoordinatesAt

/-- **Off the walls framed maps keep all coordinates.** -/
theorem IsFramedMap.exists_coordinates_eq [FiniteDimensional ℝ Q.Vec] (hW : W.IsManifold B)
    (hC : C ⊆ B) (hW' : W'.wall ⊆ W'.space) (hρ : ParameterSpace.IsSmooth ρ)
    (hρC : MapsTo ρ C C') (hf : W.IsFramedMap W' ρ C f F)
    (hfs : Q.IsSmoothOn f {w ∈ W.space | w.2 ∈ C}) (hw : w ∈ W.space) (hwC : w.2 ∈ C)
    (hwW : (f w, ρ w.2) ∉ W'.wall) {m' : Set ℝ × Set ℝ}
    {φ' : (Fin W'.dim → ℝ) × Q'.Vec → Fin 3 → ℝ} {κ' : (Fin 3 → ℝ) × Q'.Vec → Fin W'.dim → ℝ}
    (h' : W'.IsCoordinatesAt C' (f w, ρ w.2) m' φ' κ') :
    ∃ φ κ, W.IsCoordinatesAt C w (univ, ∅) φ κ ∧
      ∀ᶠ z in 𝓝 w, z ∈ W.space → z.2 ∈ C → φ (Q.toVec z) = φ' (Q'.toVec (f z, ρ z.2)) := by
  have := FiniteDimensional.complete ℝ Q.Vec
  obtain ⟨m, φ₀, κ₀, h⟩ := hW.exists_isCoordinatesAt hC hw
  have hfw := hf.mapsTo w hw hwC
  have hwW₀ : w ∉ W.wall := fun h => hwW (hf.wall w h hwC).1
  obtain rfl := h.eq_of_notMem_wall hw hwC hwW₀
  obtain ⟨g, hg, hfg⟩ := hfs w ⟨hw, hwC⟩
  have hfg := eventually_nhdsWithin_iff.1 hfg
  -- the new coordinates
  let r : (Fin W.dim → ℝ) × Q.Vec → (Fin W'.dim → ℝ) × Q'.Vec := fun v =>
    (g v, Q'.vec (ρ (Q.retract v.2)))
  have hr : ∀ᶠ v in 𝓝 (Q.toVec w), ContDiffAt ℝ ∞ r v := hg.mono fun v hv =>
    hv.prodMk (ContDiff.comp (g := fun v => Q'.vec (ρ (Q.retract v))) hρ contDiff_snd).contDiffAt
  have hrz : ∀ᶠ z in 𝓝 w, z ∈ W.space → z.2 ∈ C → r (Q.toVec z) = Q'.toVec (f z, ρ z.2) :=
    hfg.mono fun z hz h1 h2 => Prod.ext (hz ⟨h1, h2⟩).symm
      (congrArg (fun b => Q'.vec (ρ b)) (Q.retract_vec z.2))
  have hrw := hrz.self_of_nhds hw hwC
  have hrt : Tendsto r (𝓝 (Q.toVec w)) (𝓝 (Q'.toVec (f w, ρ w.2))) :=
    hrw ▸ hr.self_of_nhds.continuousAt
  -- in terms of the old ones
  let x : (Fin 3 → ℝ) × Q.Vec := (φ₀ (Q.toVec w), Q.vec w.2)
  have hκw : κ₀ x = w.1 := h.symm_apply hw hwC
  have hκt : Tendsto (fun y : (Fin 3 → ℝ) × Q.Vec => (κ₀ y, y.2)) (𝓝 x) (𝓝 (Q.toVec w)) := by
    have := h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto.prodMk_nhds
      (continuous_snd.tendsto x)
    rwa [hκw] at this
  let Φ : (Fin 3 → ℝ) × Q.Vec → Fin 3 → ℝ := fun y => φ' (r (κ₀ y, y.2))
  have hΦ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Φ y := by
    filter_upwards [h.contDiffAt_symm, hκt.eventually hr,
      (hrt.comp hκt).eventually h'.contDiffAt] with y h1 h2 h3
    exact h3.comp y (h2.comp y (h1.prodMk contDiffAt_snd))
  have hb : Function.Bijective fun a => fderiv ℝ Φ x (a, 0) := by
    obtain ⟨L, hL, hLF⟩ := hf.hasFDerivWithinAt w hw hwC
    have hK : HasFDerivAt (fun q => κ₀ (q, Q.vec w.2)) _ (φ₀ (Q.toVec w)) :=
      (h.contDiffAt_symm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
        (f := fun q => (q, Q.vec w.2)) _ (hasFDerivAt_prodMk_left _ _)
    have hz : Tendsto (fun q => (κ₀ (q, Q.vec w.2), w.2)) (𝓝 (φ₀ (Q.toVec w))) (𝓝 w) := by
      have := hK.continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x := w.2))
      rwa [hκw] at this
    have hmem : ∀ᶠ q in 𝓝 (φ₀ (Q.toVec w)), (κ₀ (q, Q.vec w.2), w.2) ∈ W.space := by
      filter_upwards [hz.eventually h.mem_space,
        (Continuous.prodMk_left (Q.vec w.2)).continuousAt.eventually h.left_inv] with q h1 h2
      exact (h1 hwC).2 ⟨mem_univ _, congrArg (fun y => κ₀ (y, Q.vec w.2)) h2⟩
    have hLK := hL.comp_hasFDerivAt_of_eq _ hK hmem hκw.symm
    have hφ' : HasFDerivAt (fun y => φ' (y, Q'.vec (ρ w.2)))
        (fderiv ℝ φ' (Q'.toVec (f w, ρ w.2)) ∘L .inl ℝ _ _) (f (κ₀ x, w.2)) := by
      rw [hκw]
      exact (h'.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
        (f := fun y => (y, Q'.vec (ρ w.2))) _ (hasFDerivAt_prodMk_left _ _)
    have hΦ' : HasFDerivAt (fun q => Φ (q, Q.vec w.2)) _ (φ₀ (Q.toVec w)) :=
      (hΦ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
        (f := fun q => (q, Q.vec w.2)) _ (hasFDerivAt_prodMk_left _ _)
    have hd (a : Fin 3 → ℝ) : fderiv ℝ Φ x (a, 0) =
        fderiv ℝ φ' (Q'.toVec (f w, ρ w.2)) (L (fderiv ℝ κ₀ x (a, 0)), 0) := by
      refine DFunLike.congr_fun (hΦ'.unique ((HasFDerivAt.comp (φ₀ (Q.toVec w)) hφ'
        hLK).congr_of_eventuallyEq ?_)) a
      filter_upwards [hmem, hz.eventually hrz] with q h2 h3
      exact congrArg φ' (h3 h2 hwC)
    have hinj : Function.Injective ((fderiv ℝ Φ x).toLinearMap ∘ₗ .inl ℝ (Fin 3 → ℝ) Q.Vec) := by
      refine (injective_iff_map_eq_zero _).2 fun a (ha : fderiv ℝ Φ x (a, 0) = 0) => ?_
      obtain ⟨hinj, ht⟩ := (h.isChartAt hW.subset).tangent_eq.self_of_nhdsWithin ⟨hw, hwC⟩
      obtain ⟨-, ht'⟩ := (h'.isChartAt hW').tangent_eq.self_of_nhdsWithin ⟨hfw, hρC hwC⟩
      have hS : (W.inter {z | z.2 ∈ C}).tangent w = W.tangent w := by simp [tangent, hwC]
      have hS' : (W'.inter {z | z.2 ∈ C'}).tangent (f w, ρ w.2) = W'.tangent (f w, ρ w.2) := by
        simp [tangent, hρC hwC]
      rw [hS] at ht
      rw [hS'] at ht'
      set u := fderiv ℝ κ₀ x (a, 0)
      have hu : u ∈ W.tangent w :=
        ht ▸ ⟨a, fun h => (one_ne_zero (h.le (mem_univ (1 : ℝ)))).elim, rfl⟩
      have hm : MapsTo (fun y => f (y, w.2)) {y | (y, w.2) ∈ W.space} {y | (y, ρ w.2) ∈ W'.space} :=
        fun y hy => hf.mapsTo (y, w.2) hy hwC
      have hLu : L u ∈ W'.tangent (f w, ρ w.2) :=
        tangentConeAt_mono hm.image_subset (hL.mapsTo_tangent_cone hu)
      obtain ⟨v, -, hv⟩ := ht' ▸ hLu
      have hv : fderiv ℝ κ' (φ' (Q'.toVec (f w, ρ w.2)), Q'.vec (ρ w.2)) (v, 0) = L u := hv
      have hLu0 : L u = 0 := by
        have h1 := (hd a).symm.trans ha
        rw [← hv, h'.fderiv_fderiv hfw (hρC hwC)] at h1
        rw [← hv, h1, ← Prod.zero_eq_mk, map_zero]
      have hF : F w 0 *ᵥ (W.frame w *ᵥ u) = 0 := by
        rw [← hLF u hu, hLu0, Matrix.mulVec_zero]
      have h0 : fderiv ℝ κ₀ x (0, 0) = 0 := map_zero _
      exact hinj ((hW.injOn w hw hu (ht ▸ ⟨0, fun _ => rfl, h0⟩)
        ((Matrix.eq_zero_of_mulVec_eq_zero (fun h => hwW (hf.singular w hw hwC h).1) hF).trans
          (Matrix.mulVec_zero _).symm)).trans h0.symm)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  obtain ⟨κ, hκ⟩ := (h.isChartAt hW.subset).exists_comp h.mem_wallModels hΦ hb
    (.of_forall fun _ => ⟨Iff.rfl, Iff.rfl⟩)
  have hψ : ∀ᶠ z in 𝓝 w, z ∈ W.space → z.2 ∈ C →
      Φ (φ₀ (Q.toVec z), Q.vec z.2) = φ' (Q'.toVec (f z, ρ z.2)) := by
    filter_upwards [h.mem_space, hrz] with z h1 h2 hz hzC
    exact congrArg φ' ((congrArg (fun y => r (y, Q.vec z.2)) ((h1 hzC).1 hz).2).trans (h2 hz hzC))
  exact ⟨_, κ, (isCoordinatesAt_iff hW.subset).2
    ⟨hκ, (congrFun (hψ.self_of_nhds hw hwC) 2).trans h'.height⟩, hψ⟩

/-- The map `f` over the map `ρ` of the parameters is a fold at the point `w`: for all coordinates
near the image there are coordinates near `w` such that `f` keeps the first two of them, and the
side on which the image of a point lies depends only on the side on which this point lies. -/
def IsFoldAt (W : FramedFamily Q) (W' : FramedFamily Q') (ρ : Q.Point → Q'.Point) (C : Set Q.Point)
    (C' : Set Q'.Point) (f : Q.Points W.dim → Fin W'.dim → ℝ) (w : Q.Points W.dim) : Prop :=
  ∀ m' φ' κ', W'.IsCoordinatesAt C' (f w, ρ w.2) m' φ' κ' →
    ∃ m φ κ, ∃ e : SignType → SignType, W.IsCoordinatesAt C w m φ κ ∧
      ∀ᶠ z in 𝓝 w, z ∈ W.space → z.2 ∈ C →
        φ (Q.toVec z) 0 = φ' (Q'.toVec (f z, ρ z.2)) 0 ∧
        φ (Q.toVec z) 1 = φ' (Q'.toVec (f z, ρ z.2)) 1 ∧
        SignType.sign (φ' (Q'.toVec (f z, ρ z.2)) 2) = e (SignType.sign (φ (Q.toVec z) 2))

/-- Composites of folds are folds. -/
theorem IsFoldAt.comp (hρ : ParameterSpace.IsSmooth ρ) (hρC : MapsTo ρ C C')
    (hf : W.IsFramedMap W' ρ C f F) (hw : w ∈ W.space) (hwC : w.2 ∈ C)
    (h : W.IsFoldAt W' ρ C C' f w) (h' : W'.IsFoldAt W'' ρ' C' C'' g (f w, ρ w.2)) :
    W.IsFoldAt W'' (ρ' ∘ ρ) C C'' (fun z => g (f z, ρ z.2)) w := by
  intro m'' φ'' κ'' h''
  obtain ⟨m', φ', κ', e', hφ', he'⟩ := h' m'' φ'' κ'' h''
  obtain ⟨m, φ, κ, e, hφ, he⟩ := h m' φ' κ' hφ'
  refine ⟨m, φ, κ, e' ∘ e, hφ, ?_⟩
  have hc : ContinuousWithinAt (fun z => (f z, ρ z.2)) {w ∈ W.space | w.2 ∈ C} w :=
    (hf.continuousOn_map w ⟨hw, hwC⟩).prodMk
      (hρ.continuous.comp' continuous_snd).continuousWithinAt
  filter_upwards [he, eventually_nhdsWithin_iff.1 (hc.eventually he')] with z h1 h2 hz hzC
  obtain ⟨h3, h4, h5⟩ := h1 hz hzC
  obtain ⟨h6, h7, h8⟩ := h2 ⟨hz, hzC⟩ (hf.mapsTo z hz hzC) (hρC hzC)
  exact ⟨h3.trans h6, h4.trans h7, h8.trans (congrArg e' h5)⟩

/-- Off the walls framed maps are folds. -/
theorem IsFramedMap.isFoldAt_of_notMem_wall [FiniteDimensional ℝ Q.Vec] (hW : W.IsManifold B)
    (hC : C ⊆ B) (hW' : W'.wall ⊆ W'.space) (hρ : ParameterSpace.IsSmooth ρ)
    (hρC : MapsTo ρ C C') (hf : W.IsFramedMap W' ρ C f F)
    (hfs : Q.IsSmoothOn f {w ∈ W.space | w.2 ∈ C}) (hw : w ∈ W.space) (hwC : w.2 ∈ C)
    (hwW : (f w, ρ w.2) ∉ W'.wall) : W.IsFoldAt W' ρ C C' f w := by
  intro m' φ' κ' h'
  obtain ⟨φ, κ, h, hφ⟩ := hf.exists_coordinates_eq hW hC hW' hρ hρC hfs hw hwC hwW h'
  exact ⟨_, φ, κ, _root_.id, h, hφ.mono fun z hz h1 h2 =>
    ⟨congrFun (hz h1 h2) 0, congrFun (hz h1 h2) 1, congrArg (fun y => SignType.sign (y 2))
      (hz h1 h2).symm⟩⟩

end HigherFusion.FramedFamily

end
