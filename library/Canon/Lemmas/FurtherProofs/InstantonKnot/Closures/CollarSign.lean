/-
The sign of a collar of a surface in an oriented 3-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Topology.OrientationPreservingProd

/-!
# The sign of a collar

An injective continuous map of a connected oriented surface times the line into an oriented
3-manifold preserves or reverses orientation, by one sign for the whole surface.  No map is smooth;
signs are local degrees.

## Main definition

* `InstantonKnot.readIn L V κ`: such a map read in a parameter of the surface.

## Main results

* `InstantonKnot.exists_collarSign`: the sign.
-/

open Set Topology Filter Module Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Manifold

variable {S Z : Type*} {H : Type*} [TopologicalSpace H] {n : ℕ}
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [TopologicalSpace Z] [ChartedSpace H Z]
  [IsManifold I 1 Z]

/-- The sign of a linear map. -/
theorem exists_linearSign (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ d : ℤ, d = 1 ∧ 0 < LinearMap.det A.toLinearMap ∨ d = -1 ∧ LinearMap.det A.toLinearMap < 0 :=
  A.isUnit_det'.ne_zero.lt_or_gt.elim (fun h => ⟨-1, .inr ⟨rfl, h⟩⟩) fun h => ⟨1, .inl ⟨rfl, h⟩⟩

/-- The sign of a map that is another one after a linear map and a map of local degree one. -/
theorem hasLocalSign_of_factor {o : Manifold.Orientation I Z} {f f' : EuclideanSpace ℝ (Fin n) → Z}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {a d : ℤ}
    (hd : d = 1 ∧ 0 < LinearMap.det B.toLinearEquiv.toLinearMap ∨
      d = -1 ∧ LinearMap.det B.toLinearEquiv.toLinearMap < 0)
    (hG : IsOrientationPreservingAt G y) (h : o.HasLocalSign f (B (G y)) a)
    (he : ∀ᶠ z in 𝓝 y, f (B (G z)) = f' z) : o.HasLocalSign f' y (d * a) := by
  have h1 := Orientation.HasLocalSign.comp_linear_add (f := f) (y := G y) B 0 hd (by rwa [add_zero])
  simp only [add_zero] at h1
  exact (h1.comp_isOrientationPreservingAt hG).congr he

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]

/-- A map of a surface times the line, read in a parameter of the surface. -/
def readIn (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) (V : S × ℝ → Y)
    (κ : EuclideanSpace ℝ (Fin 2) → S) (w : EuclideanSpace ℝ (Fin 3)) : Y :=
  V (κ (L w).1, (L w).2)

variable {L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ} {V : S × ℝ → Y}
  {κ : EuclideanSpace ℝ (Fin 2) → S} {U : Set (EuclideanSpace ℝ (Fin 2))}

theorem isOpen_preimage_prod (hU : IsOpen U) : IsOpen (L ⁻¹' (U ×ˢ univ)) :=
  (hU.prod isOpen_univ).preimage L.continuous

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [ChartedSpace H' Y]
  [IsManifold J 1 Y] in
theorem continuousOn_readIn (hV : Continuous V) (hκ : ContinuousOn κ U) :
    ContinuousOn (readIn L V κ) (L ⁻¹' (U ×ˢ univ)) :=
  hV.comp_continuousOn ((hκ.comp (continuous_fst.comp L.continuous).continuousOn
    fun _ hv => hv.1).prodMk (continuous_snd.comp L.continuous).continuousOn)

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y] in
theorem injOn_readIn (hV : Injective V) (hκ : InjOn κ U) :
    InjOn (readIn L V κ) (L ⁻¹' (U ×ˢ univ)) := fun _ hv _ hw h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hV h)
  exact L.injective (Prod.ext (hκ hv.1 hw.1 h1) h2)

/-- The sign of a map of a surface times the line at one point. -/
theorem exists_pointSign (oS : Manifold.Orientation (𝓡 2) S) (oY : Manifold.Orientation J Y)
    (hV : Continuous V) (hVi : Injective V) (p : S) (t : ℝ) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ κ U w s, IsOpen U → ContinuousOn κ U → InjOn κ U → w ∈ U →
      κ w = p → oS.HasLocalSign κ w s → oY.HasLocalSign (readIn L V κ) (L.symm (w, t)) (s * c) := by
  set ψ := extChartAt (𝓡 2) p with hψ
  have hT : IsOpen ψ.target := isOpen_extChartAt_target p
  have hp : p ∈ ψ.source := mem_extChartAt_source p
  have hm : L.symm (ψ p, t) ∈ L ⁻¹' (ψ.target ×ˢ univ) := by
    rw [mem_preimage, L.apply_symm_apply]
    exact ⟨ψ.map_source hp, trivial⟩
  obtain ⟨a, ha⟩ := Orientation.exists_hasLocalSign (by norm_num) oY (isOpen_preimage_prod hT)
    (continuousOn_readIn (L := L) hV (continuousOn_extChartAt_symm p))
    (injOn_readIn hVi ψ.symm.injOn) hm
  obtain ⟨b, hb⟩ := Orientation.exists_hasLocalSign le_rfl oS hT (continuousOn_extChartAt_symm p)
    ψ.symm.injOn (ψ.map_source hp)
  refine ⟨b * a, ?_, ?_⟩
  · rcases ha.eq_one_or_neg_one with rfl | rfl <;> rcases hb.eq_one_or_neg_one with rfl | rfl <;>
      norm_num
  rintro κ U w s hU hκ hκi hw hwp hs
  have hs' := hs
  obtain ⟨A, -, hA⟩ := hs
  obtain ⟨d, hd⟩ := exists_linearSign A
  let B : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := A.toContinuousLinearEquiv
  rw [hwp] at hA
  have hev : ∀ᶠ z in 𝓝 w, ψ.symm (B (A.symm (ψ (κ z)))) = κ z := by
    have hc := (hκ.continuousAt (hU.mem_nhds hw)).tendsto
    rw [hwp] at hc
    filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := 𝓡 2) p)] with z hz
    rw [show B (A.symm (ψ (κ z))) = ψ (κ z) from A.apply_symm_apply _]
    exact ψ.left_inv hz
  have h1 : s = d * b := hs'.unique hU hκ hκi hw (hasLocalSign_of_factor B hd hA (by
    rwa [hwp, show B (A.symm (ψ p)) = ψ p from A.apply_symm_apply _]) hev)
  let B' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    L.trans ((B.prodCongr (.refl ℝ ℝ)).trans L.symm)
  have hdet : LinearMap.det B'.toLinearEquiv.toLinearMap = LinearMap.det A.toLinearMap := by
    refine (LinearMap.det_conj (A.toLinearMap.prodMap .id) L.symm.toLinearEquiv).trans ?_
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have hy : B' (L.symm (Prod.map (fun z => A.symm (ψ (κ z))) id (L (L.symm (w, t))))) =
      L.symm (ψ p, t) := by
    simp only [L.apply_symm_apply, Prod.map_apply, id_eq, hwp, B',
      ContinuousLinearEquiv.trans_apply]
    exact congrArg L.symm (Prod.ext (A.apply_symm_apply _) rfl)
  have hb2 : b * b = 1 := by rcases hb.eq_one_or_neg_one with rfl | rfl <;> norm_num
  rw [h1, show d * b * (b * a) = d * a by linear_combination d * a * hb2]
  refine hasLocalSign_of_factor (f := readIn L V ψ.symm) B' (hdet ▸ hd)
    ((hA.prodMap_id t).conj L.symm) (hy ▸ ha) ?_
  have hL : Tendsto (fun z => (L z).1) (𝓝 (L.symm (w, t))) (𝓝 w) :=
    (continuous_fst.comp L.continuous).tendsto' _ _ (by simp)
  filter_upwards [hL.eventually hev] with z hz
  refine congrArg V (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ hz
    simp [B', B, ψ]
  · simp [B']

/-- **The sign of a collar.**  An injective continuous map of a connected oriented surface times the
line to an oriented 3-manifold has one sign. -/
theorem exists_collarSign [ConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S)
    (oY : Manifold.Orientation J Y) (hV : Continuous V) (hVi : Injective V) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ κ U w t s, IsOpen U → ContinuousOn κ U → InjOn κ U → w ∈ U →
      oS.HasLocalSign κ w s → oY.HasLocalSign (readIn L V κ) (L.symm (w, t)) (s * c) := by
  choose c hc1 hc using fun q : S × ℝ => exists_pointSign (L := L) oS oY hV hVi q.1 q.2
  have hloc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).2 fun ⟨p, t⟩ => by
    set ψ := extChartAt (𝓡 2) p
    have hT : IsOpen ψ.target := isOpen_extChartAt_target p
    have hp : p ∈ ψ.source := mem_extChartAt_source p
    have hκ : ContinuousOn ψ.symm ψ.target := continuousOn_extChartAt_symm p
    have hm : ∀ p' t', p' ∈ ψ.source → L.symm (ψ p', t') ∈ L ⁻¹' (ψ.target ×ˢ univ) :=
      fun p' t' h => by
        rw [mem_preimage, L.apply_symm_apply]
        exact ⟨ψ.map_source h, trivial⟩
    obtain ⟨b, hb⟩ := Orientation.exists_hasLocalSign le_rfl oS hT hκ ψ.symm.injOn (ψ.map_source hp)
    have h1 := hc (p, t) ψ.symm ψ.target (ψ p) b hT hκ ψ.symm.injOn (ψ.map_source hp)
      (ψ.left_inv hp) hb
    have hψ : Tendsto (fun q : S × ℝ => ψ q.1) (𝓝 (p, t)) (𝓝 (ψ p)) :=
      (continuousAt_extChartAt (I := 𝓡 2) p).tendsto.comp (continuous_fst.tendsto (p, t))
    have hψ' : Tendsto (fun q : S × ℝ => L.symm (ψ q.1, q.2)) (𝓝 (p, t)) (𝓝 (L.symm (ψ p, t))) :=
      (L.symm.continuous.tendsto _).comp (hψ.prodMk_nhds (continuous_snd.tendsto (p, t)))
    filter_upwards [hψ.eventually (hb.eventually hT hκ ψ.symm.injOn (ψ.map_source hp)),
      hψ'.eventually (h1.eventually (isOpen_preimage_prod hT) (continuousOn_readIn hV hκ)
        (injOn_readIn hVi ψ.symm.injOn) (hm p t hp)),
      (continuous_fst.tendsto (p, t)).eventually (extChartAt_source_mem_nhds (I := 𝓡 2) p)]
      with q h2 h3 h4
    have h5 := hc q ψ.symm ψ.target (ψ q.1) b hT hκ ψ.symm.injOn (ψ.map_source h4)
      (ψ.left_inv h4) h2
    have h6 := h5.unique (isOpen_preimage_prod hT) (continuousOn_readIn hV hκ)
      (injOn_readIn hVi ψ.symm.injOn) (hm q.1 q.2 h4) h3
    rcases hb.eq_one_or_neg_one with rfl | rfl <;> linarith
  obtain ⟨p₀⟩ : Nonempty S := inferInstance
  refine ⟨c (p₀, 0), hc1 _, fun κ U w t s hU hκ hκi hw hs => ?_⟩
  rw [hloc.apply_eq_of_preconnectedSpace (p₀, 0) (κ w, t)]
  exact hc (κ w, t) κ U w s hU hκ hκi hw rfl hs

end FurtherProofs.InstantonKnot
