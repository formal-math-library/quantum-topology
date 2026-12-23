/-
The strips swept by the two flows from the low level to the surface.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.LevelTurning
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Zones
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The two strips

From a point of the low level off the feet the first flow climbs to a point of the surface, and the
second climbs to the same point from the image of the holonomy.  A vector of the level carried up
along either of these orbits is never parallel to the field, at the top the two carried vectors
agree, and over the outside of the compact part the whole strips agree.

## Main definitions

* `FarFloer.Sutured.stripMap`: the orbit from a point to its crossing, in relative time.

## Main results

* `FarFloer.Sutured.mfderiv_stripMap_ne_smul`: the carried vectors are not parallel to the field.
* `FarFloer.Sutured.continuous_tangentMap_slice`: the carried vectors are continuous.
* `FarFloer.Sutured.SideData.stripMap_spec`, `FarFloer.Sutured.SideData.stripMap_eq_outside`: the
  strips of the two diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured

/-- Maps equal near a point have one tangent map there. -/
theorem tangentMap_congr {E H N E' H' N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J' : ModelWithCorners ℝ E' H'} [TopologicalSpace N'] [ChartedSpace H' N'] {f f' : N → N'}
    {p : TangentBundle J N} (h : f =ᶠ[𝓝 p.1] f') : tangentMap J J' f p = tangentMap J J' f' p := by
  refine Bundle.TotalSpace.ext h.eq_of_nhds ?_
  simp only [tangentMap, h.mfderiv_eq]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

/-- The orbit of a point up to its crossing of the middle level, in relative time. -/
def stripMap (g : M → ℝ) (Θ : ℝ → M → M) (σ : ℝ) (q : M) : M :=
  Θ (σ * levelTime g Θ 0 q) q

variable {L : Type*} [TopologicalSpace L] [ChartedSpace ℂ L]

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The tangent maps of the slices of a smooth map of a product are continuous on fields. -/
theorem continuous_tangentMap_slice [IsManifold (𝓡∂ 3) 1 M] [IsManifold 𝓘(ℝ, ℂ) 1 L]
    {G : ℝ × L → M} {U : Set (ℝ × L)} (hU : IsOpen U)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) 1 G U) {X : Type*} [TopologicalSpace X]
    {σ : X → ℝ} (hσ : Continuous σ) {w : X → TangentBundle 𝓘(ℝ, ℂ) L} (hw : Continuous w)
    (hmem : ∀ x, (σ x, (w x).1) ∈ U) :
    Continuous fun x => tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun l => G (σ x, l)) (w x) := by
  let P : X → TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × L) := fun x =>
    (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℂ) L).symm (⟨σ x, 0⟩, w x)
  have hP : Continuous P := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)
      (IB := 𝓘(ℝ, ℝ)) (n := 0)).continuous.comp hσ).prodMk hw)
  refine ((hG.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn).comp_continuous hP
    fun x => hmem x).congr fun x => ?_
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) G (σ x, (w x).1) :=
    (hG.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt one_ne_zero
  show tangentMapWithin _ _ G U (P x) = _
  rw [tangentMapWithin_eq_tangentMap (p := P x) (hU.uniqueMDiffOn _ (hmem x)) hd]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) G (σ x, (w x).1) (0, (w x).2) = _
  refine (mfderiv_prod_eq_add_apply hd).trans ?_
  refine (congrArg₂ (· + ·) (map_zero _) rfl).trans (zero_add _)

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  (h : IsHeightFlow v g Θ) {j : L → M} {x : L}

include h

/-- The strip map is smooth where the orbit crosses the middle level. -/
theorem contMDiffAt_stripMap (hj : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ j x)
    (hji : j x ∈ (𝓡∂ 3).interior M) (hv : v (j x) ≠ 0) (hex : ∃ t, g (Θ t (j x)) = 0) (σ : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) ∞ (fun p : ℝ × L => stripMap g Θ p.1 (j p.2))
      (σ, x) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) ∞ (fun p : ℝ × L => j p.2) (σ, x) :=
    hj.comp (σ, x) contMDiffAt_snd
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × L => levelTime g Θ 0 (j p.2)) (σ, x) :=
    (h.contMDiffAt_levelTime hji hv hex).comp (f := fun p : ℝ × L => j p.2) (σ, x) h1
  exact ContMDiffAt.comp (g := fun p : ℝ × M => Θ p.1 p.2)
    (f := fun p : ℝ × L => (p.1 * levelTime g Θ 0 (j p.2), j p.2)) (σ, x)
    (h.contMDiffAt_flow hji) ((contMDiffAt_fst.mul h2).prodMk h1)

/-- **Carried vectors.**  A vector that the inclusion of a level does not kill is not parallel to
the field when carried along the strip. -/
theorem mfderiv_stripMap_ne_smul (hj : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ j x) {c : ℝ}
    (hlevel : ∀ᶠ y in 𝓝 x, v (j y) ≠ 0 ∧ g (j y) = c) (hji : j x ∈ (𝓡∂ 3).interior M)
    (hex : ∃ t, g (Θ t (j x)) = 0) {X : TangentSpace 𝓘(ℝ, ℂ) x}
    (hX : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j x X ≠ 0) (σ r : ℝ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun y => stripMap g Θ σ (j y)) x X ≠
      r • v (stripMap g Θ σ (j x)) := by
  intro he
  obtain ⟨hv, hc⟩ := hlevel.self_of_nhds
  set q := stripMap g Θ σ (j x)
  have hqi : q ∈ (𝓡∂ 3).interior M := (h.mem_interior_iff _ _).2 hji
  have hqv : v q ≠ 0 := h.field_flow_ne_zero hv _
  have hqc : ∃ t, g (Θ t q) = c :=
    ⟨-(σ * levelTime g Θ 0 (j x)), by
      show g (Θ _ (Θ _ (j x))) = c
      rw [h.flow_neg_flow, hc]⟩
  have hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q := by
    have h1 := ((h.contMDiffAt_levelTime hqi hqv hqc).prodMk (contMDiffAt_id (x := q)))
    exact (ContMDiffAt.comp (g := fun p : ℝ × M => Θ p.1 p.2)
      (f := fun p : M => (levelTime g Θ c p, id p)) q (h.contMDiffAt_flow hqi) h1).mdifferentiableAt
        (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun y => stripMap g Θ σ (j y)) x :=
    ((contMDiffAt_stripMap h hj hji hv hex σ).comp x
      (f := fun y : L => (σ, y)) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
        (by simp)
  have hback : (fun y => levelPoint g Θ c (stripMap g Θ σ (j y))) =ᶠ[𝓝 x] j :=
    hlevel.mono fun y hy => by
      show levelPoint g Θ c (Θ _ (j y)) = j y
      rw [h.levelPoint_flow hy.1 ⟨0, by rw [h.map_zero, hy.2]⟩, h.levelPoint_self hy.1 hy.2]
  have hkill : mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q (v q) = 0 := by
    have h1 : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) (Θ 0 q)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q) := by
      rw [h.map_zero]
      exact hd.hasMFDerivAt
    have h2 := h1.comp 0 (h.isMIntegralCurve q 0)
    rw [show levelPoint g Θ c ∘ (fun t => Θ t q) = fun _ => levelPoint g Θ c q from
      funext fun t => h.levelPoint_flow hqv hqc t] at h2
    have h3 := DFunLike.congr_fun
      (hasMFDerivAt_unique h2 (hasMFDerivAt_const (levelPoint g Θ c q) (0 : ℝ))) (1 : ℝ)
    have h4 : mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q ((1 : ℝ) • v (Θ 0 q)) = 0 := h3
    rwa [one_smul, h.map_zero] at h4
  have h5 := mfderiv_comp_apply x hd hG X
  rw [show levelPoint g Θ c ∘ (fun y => stripMap g Θ σ (j y)) =
    fun y => levelPoint g Θ c (stripMap g Θ σ (j y)) from rfl, hback.mfderiv_eq, he, map_smul,
    hkill, smul_zero] at h5
  exact hX h5

omit [CompactSpace M] L in
/-- Along the strip of a point between the levels the height stays between the levels. -/
theorem height_stripMap_mem {q : M} (hv : v q ≠ 0) (hq : g q ≤ 0)
    (hex : ∃ t, g (Θ t q) = 0) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    g (stripMap g Θ σ q) ∈ Icc (g q) 0 := by
  have hmono := h.strictMono_height hv
  have h0 : g (Θ (levelTime g Θ 0 q) q) = 0 := IsHeightFlow.apply_levelTime hex
  have hT : 0 ≤ levelTime g Θ 0 q := hmono.le_iff_le.1 (by simp only [h.map_zero, h0]; exact hq)
  refine ⟨?_, ?_⟩
  · simpa [stripMap, h.map_zero] using hmono.monotone (mul_nonneg hσ.1 hT)
  · exact (hmono.monotone (mul_le_of_le_one_left hT hσ.2)).trans_eq h0

omit h

namespace SideData

variable (P : SideData D D')

/-- The strips of a point of the low level below a point of the surface off the circles. -/
theorem stripMap_spec {w : D.Surface} (hw : ∀ i, w ∉ range (D.lower i)) :
    (∃ t, D.height (P.Θ t (levelPoint D.height P.Θ P.c (D.inclusion w))) = 0) ∧
    (∃ t, D'.height (P.Θ' t (levelPoint D'.height P.Θ' P.c (D.inclusion w))) = 0) ∧
    stripMap D.height P.Θ 1 (levelPoint D.height P.Θ P.c (D.inclusion w)) = D.inclusion w ∧
    stripMap D'.height P.Θ' 1 (levelPoint D'.height P.Θ' P.c (D.inclusion w)) = D.inclusion w := by
  obtain ⟨-, -, h1, h2⟩ := P.side.levelPoint_low P.neg_one_lt P.c_neg.le P.c_lt hw
  obtain ⟨-, -, h1', h2'⟩ := P.side'.levelPoint_low P.neg_one_lt P.c_neg.le P.c_lt' hw
  exact ⟨h1, h1', by simpa [stripMap, levelPoint] using h2,
    by simpa [stripMap, levelPoint] using h2'⟩

/-- Over the outside the two strips agree. -/
theorem stripMap_eq_outside {w : D.Surface} (hw : w ∉ interior P.core) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    stripMap D'.height P.Θ' σ (levelPoint D.height P.Θ P.c (D.inclusion w)) =
      stripMap D.height P.Θ σ (levelPoint D.height P.Θ P.c (D.inclusion w)) ∧
    D'.field (stripMap D.height P.Θ σ (levelPoint D.height P.Θ P.c (D.inclusion w))) =
      D.field (stripMap D.height P.Θ σ (levelPoint D.height P.Θ P.c (D.inclusion w))) := by
  have hoff : ∀ i, w ∉ range (D.lower i) := fun i hi =>
    hw (P.nearCircles_subset (P.circle_subset i ⟨w, hi, rfl⟩))
  have h := P.side.flow
  have h' := P.side'.flow
  obtain ⟨hwi, hw0⟩ := inclusion_mem D w
  obtain ⟨hli, hlc, hlt, -⟩ := P.side.levelPoint_low P.neg_one_lt P.c_neg.le P.c_lt hoff
  have hvw : P.v (D.inclusion w) ≠ 0 := P.side.field_ne_zero_of_eq_zero hw0
  have hw0' : D'.height (D.inclusion w) = 0 := (P.side'.range_eq.subset (mem_range_self w)).2
  have hvw' : P.v' (D.inclusion w) ≠ 0 := P.side'.field_ne_zero_of_eq_zero hw0'
  set T := levelTime D.height P.Θ P.c (D.inclusion w)
  have hl : levelPoint D.height P.Θ P.c (D.inclusion w) = P.Θ T (D.inclusion w) := rfl
  rw [hl] at hlc hlt ⊢
  have hvl : P.v (P.Θ T (D.inclusion w)) ≠ 0 := h.field_flow_ne_zero hvw _
  have hT : levelTime D.height P.Θ 0 (P.Θ T (D.inclusion w)) = -T :=
    h.levelTime_eq hvl (by rw [h.flow_neg_flow, hw0])
  obtain ⟨e1, -⟩ := P.agree w hw T hlc.ge (hlc.trans_le P.c_neg.le)
  have hT' : levelTime D'.height P.Θ' 0 (P.Θ T (D.inclusion w)) = -T := by
    rw [← e1]
    exact h'.levelTime_eq (h'.field_flow_ne_zero hvw' _) (by rw [h'.flow_neg_flow, hw0'])
  have hm := height_stripMap_mem h hvl (hlc.trans_le P.c_neg.le) hlt hσ
  rw [stripMap, hT, ← h.map_add] at hm
  obtain ⟨e2, e3⟩ := P.agree w hw _ (hlc.ge.trans hm.1) hm.2
  have hpt : P.Θ (σ * -T + T) (D.inclusion w) =
      stripMap D.height P.Θ σ (P.Θ T (D.inclusion w)) := by rw [stripMap, hT, h.map_add]
  refine ⟨?_, Eq.subst (motive := fun x => D'.field x = D.field x) hpt e3⟩
  rw [← hpt, ← e2, stripMap, hT', h'.map_add, e1]

end SideData

end FarFloer.Sutured

end
