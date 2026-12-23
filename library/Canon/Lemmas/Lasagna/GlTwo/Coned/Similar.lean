/-
Setups related by a similarity of space-time.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.SetupAgree

/-!
# Setups related by a similarity of space-time

Let two frames be related over an open set of space-time by a similarity `z ↦ a + l • z` there and
by a map `φ` of four-space that carries the coordinates of balls of the first to those of balls of
the second.  Then the places correspond, the inner spheres are seen alike in the directions at
them, as directions do not notice the ratio `l`, and setups with one width and radii in that ratio
send corresponding points to corresponding points.

## Main definitions and results

* `BallFrame.IsSimilarOn`: the relation.
* `BallFrame.IsSimilarOn.place_eq`, `BallFrame.IsSimilarOn.coneDir_eq`: places and directions.
* `BallFrame.IsSimilarOn.coneMap_eq`: the maps into the regions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P']

/-- Directions do not notice a positive factor. -/
theorem dirDiffeo_eq_of_smul {A A' : E4 ≃L[ℝ] E4} {c : ℝ} (hc : 0 < c)
    (h : ∀ v, A' v = c • A v) : dirDiffeo A' = dirDiffeo A :=
  Diffeomorph.ext fun x => Subtype.ext <| by
    rw [coe_dirDiffeo, coe_dirDiffeo, h, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul,
      mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Twists of one aim and scale, spun over radii in a ratio, are in that ratio. -/
theorem spin_smul_eq {T : Twist P} {T' : Twist P'} {ρ : P → ℝ} {ρ' : P' → ℝ} {p : P} {p' : P'}
    (ha : T'.aim p' = T.aim p) (hs : T'.scale p' = T.scale p) {l : ℝ} (hl : 0 < l)
    (hρ : ρ' p' = l * ρ p) (v : E4) :
    spin T' ρ' (p', l • v) = l • spin T ρ (p, v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [spin]
  have e : ∀ r, spinTime ρ' (p', l * r) = spinTime ρ (p, r) := fun r => by
    simp only [spinTime, hρ]
    rw [show 4 * (l * r) = l * (4 * r) by ring, mul_div_mul_left _ _ hl.ne']
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  conv_lhs => rw [← Manifold.SphereCone.norm_smul_radial Pole.pole hv, smul_smul]
  conv_rhs => rw [← Manifold.SphereCone.norm_smul_radial Pole.pole hv]
  simp only [spin, sphereWise_smul _ (mul_pos hl hr), sphereWise_smul _ hr, spinStage, e,
    Twist.toDiffeo_eq_of_eq ha hs, smul_smul]

variable {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}
  {T T' : SphereLink} {D : Lasagna.Diagram L T} {D' : Lasagna.Diagram L' T'}

/-- The linear part at a place is the differential of the view in the coordinates. -/
theorem BallFrame.hasFDerivAt_chartMap (F : BallFrame P D) (i : ι) (p : P) :
    HasFDerivAt (fun v => F.chartMap i (p, v)) (linearPart (F.chartMap i) p) 0 :=
  HasFDerivAt.comp (g := F.chartMap i) (0 : E4)
    (((F.contDiffOn_chartMap i).contDiffAt ((F.isOpen_chartDom i).mem_nhds
      (F.mem_chartDom_zero i p))).differentiableAt (by simp)).hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p 0)

/-- The frame `F'` is, over the set `O` of space-time, the frame `F` carried by `φ` and seen
through the similarity `z ↦ a + l • z`. -/
structure BallFrame.IsSimilarOn (F : BallFrame P D) (F' : BallFrame P' D') (p : P) (p' : P')
    (σ : ι → ι') (φ : E4 → E4) (a : R3 × ℝ) (l : ℝ) (O : Set (R3 × ℝ)) : Prop where
  /-- The ratio is positive. -/
  pos : 0 < l
  /-- The set is open. -/
  isOpen : IsOpen O
  /-- It lies below time `0`, as does its image. -/
  neg : ∀ z ∈ O, z.2 < 0 ∧ (a + l • z).2 < 0
  /-- It contains the places. -/
  place_mem : ∀ i, F.place i p ∈ O
  /-- The map is injective on the closed ball. -/
  injOn : InjOn φ (closedBall 0 1)
  /-- It carries the view over the set to the view over the image. -/
  view : ∀ z ∈ O, F'.view.toFun (p', a + l • z) = φ (F.view.toFun (p, z))
  /-- The spheres are turned alike. -/
  sphereCoord : ∀ i, F'.sphereCoord (σ i) p' = F.sphereCoord i p
  /-- It carries the coordinates near the closed unit balls. -/
  coord : ∀ i, ∀ᶠ v in 𝓝ˢ (closedBall (0 : E4) 1), F'.coord (σ i) (p', v) = φ (F.coord i (p, v))

namespace BallFrame.IsSimilarOn

variable {F : BallFrame P D} {F' : BallFrame P' D'} {p : P} {p' : P'} {σ : ι → ι'} {φ : E4 → E4}
  {a : R3 × ℝ} {l : ℝ} {O : Set (R3 × ℝ)} (h : F.IsSimilarOn F' p p' σ φ a l O)
include h

theorem middle_eq (i : ι) : F'.middle (σ i) p' = φ (F.middle i p) :=
  (h.coord i).self_of_nhdsSet 0 (mem_closedBall_self zero_le_one)

/-- The places correspond. -/
theorem place_eq (i : ι) : F'.place (σ i) p' = a + l • F.place i p := by
  rw [BallFrame.place, h.middle_eq i, ← (F.place_spec i p).2, ← h.view _ (h.place_mem i)]
  exact F'.view.place_apply' p' _ (h.neg _ (h.place_mem i)).2

/-- Corresponding balls have different indices. -/
theorem injective_index : Injective σ := fun i j e => by
  have hp := congrArg (fun k => F'.place k p') e
  simp only [h.place_eq, add_right_inj] at hp
  have hm : F.middle i p = F.middle j p := by
    rw [← (F.place_spec i p).2, ← (F.place_spec j p).2, smul_right_injective _ h.pos.ne' hp]
  by_contra hne
  exact Set.disjoint_left.1 (D.disjoint' hne) (hm ▸ F.middle_mem i p) (F.middle_mem j p)

/-- Near a place the views in the coordinates are in the ratio. -/
theorem chartMap_eq (i : ι) {v : E4} (hv : (p, v) ∈ F.chartDom i)
    (hO : F.place i p + spaceTime v ∈ O)
    (hc : F'.coord (σ i) (p', F.chartMap i (p, v)) = φ (F.coord i (p, F.chartMap i (p, v)))) :
    F'.chartMap (σ i) (p', l • v) = F.chartMap i (p, v) := by
  obtain ⟨ht, hn⟩ := hv
  have e : F.seen i (p, v) = (p, F.view.toFun (p, F.place i p + spaceTime v)) := rfl
  rw [e] at ht
  simp only [BallFrame.chartMap, BallFrame.seen, map_smul, h.place_eq] at hc ⊢
  rw [F.coord_coordInv i ht] at hc
  rw [add_assoc, ← smul_add, h.view _ hO, ← hc]
  exact F'.coordInv_coord _ (F'.mem_source' _ _ _ (le_of_lt hn))

/-- The linear parts at the places are in the inverse ratio. -/
theorem linearPart_eq (i : ι) (v : E4) :
    linearPart (F'.chartMap (σ i)) p' (l • v) = linearPart (F.chartMap i) p v := by
  have hev : (fun v => F'.chartMap (σ i) (p', l • v)) =ᶠ[𝓝 0] fun v => F.chartMap i (p, v) := by
    have hO : ∀ᶠ v : E4 in 𝓝 0, F.place i p + spaceTime v ∈ O :=
      ((continuous_const.add spaceTime.continuous).tendsto' 0 (F.place i p) (by simp)).eventually
        (h.isOpen.mem_nhds (h.place_mem i))
    have hD : ∀ᶠ v : E4 in 𝓝 0, (p, v) ∈ F.chartDom i :=
      ((F.isOpen_chartDom i).preimage (continuous_const.prodMk continuous_id)).mem_nhds
        (F.mem_chartDom_zero i p)
    filter_upwards [hO, hD] with v hv hd
    exact h.chartMap_eq i hd hv
      ((h.coord i).self_of_nhdsSet _ (mem_closedBall_zero_iff.2 hd.2.le))
  have h1 : HasFDerivAt (fun v => F'.chartMap (σ i) (p', l • v))
      ((linearPart (F'.chartMap (σ i)) p').comp (l • ContinuousLinearMap.id ℝ E4)) 0 :=
    HasFDerivAt.comp (g := fun v => F'.chartMap (σ i) (p', v)) (0 : E4)
      (by simpa using F'.hasFDerivAt_chartMap (σ i) p') ((hasFDerivAt_id (0 : E4)).const_smul l)
  have e := h1.unique ((F.hasFDerivAt_chartMap i p).congr_of_eventuallyEq hev)
  exact congrArg (fun L : E4 →L[ℝ] E4 => L v) e

/-- The inner spheres are seen alike in the directions at the places. -/
theorem coneDir_eq (i : ι) : F'.coneDir (σ i) p' = F.coneDir i p := by
  rw [BallFrame.coneDir, BallFrame.coneDir, h.sphereCoord i]
  congr 1
  refine dirDiffeo_eq_of_smul (inv_pos.2 h.pos) fun v => ?_
  have e := h.linearPart_eq i (l⁻¹ • v)
  rw [smul_inv_smul₀ h.pos.ne', map_smul, F.linearPart_chartMap, F'.linearPart_chartMap,
    ← F.coneLinear_coe, ← F'.coneLinear_coe] at e
  exact e

/-- Setups with one width and similar radii give similar maps. -/
theorem coneMap_eq {Tw : ι → Twist P} {Tw' : ι' → Twist P'} {X : ConeSetup F Tw}
    {X' : ConeSetup F' Tw'}
    (hT : ∀ i, (Tw' (σ i)).aim p' = (Tw i).aim p ∧ (Tw' (σ i)).scale p' = (Tw i).scale p)
    (hw : X'.width p' = X.width p)
    (hc : ∀ i v, ‖v‖ ≤ 1 + 2 * X.width p → F'.coord (σ i) (p', v) = φ (F.coord i (p, v)))
    (hr : ∀ i, X'.radius (σ i) p' = l * X.radius i p)
    (hball : ∀ i v, ‖v‖ ≤ X.radius i p → F.place i p + spaceTime v ∈ O)
    (hother : ∀ j, j ∉ range σ → ∀ v, ‖v‖ ≤ 1 + 2 * X'.width p' →
      F'.coord j (p', v) ∉ φ '' closedBall 0 1)
    {z : R3 × ℝ} (hz : z ∈ O) :
    (ConeSetup.IsOff F' (p', a + l • z) ↔ ConeSetup.IsOff F (p, z)) ∧
      (ConeSetup.IsOff F (p, z) → X'.coneMap (p', a + l • z) = φ (X.coneMap (p, z))) := by
  have hwp := X.isWidth'.pos p
  set y := F.view.toFun (p, z)
  have hy : ‖y‖ ≤ 1 := F.view.norm_le_one p z
  have hy' : F'.view.toFun (p', a + l • z) = φ y := h.view z hz
  have himg : φ y ∈ φ '' closedBall 0 1 := mem_image_of_mem _ (mem_closedBall_zero_iff.2 hy)
  have hoff : ConeSetup.IsOff F' (p', a + l • z) ↔ ConeSetup.IsOff F (p, z) := by
    refine ⟨fun ho i e => ho (σ i) ?_, fun ho j e => ?_⟩
    · show a + l • z = _
      rw [h.place_eq i, ← e]
    · change a + l • z = F'.place j p' at e
      by_cases hj : j ∈ range σ
      · obtain ⟨i, rfl⟩ := hj
        rw [h.place_eq i, add_right_inj] at e
        exact ho i (smul_right_injective _ h.pos.ne' e)
      · refine hother j hj 0 (by simp; linarith [X'.isWidth'.pos p']) ?_
        rwa [show F'.coord j (p', 0) = φ y by rw [← hy', e, (F'.place_spec j p').2]; rfl]
  refine ⟨hoff, fun ho => ?_⟩
  have hnot : ∀ j, j ∉ range σ → (p', φ y) ∉ collarDom F' X'.width j := fun j hj hmem => by
    refine hother j hj _ hmem.2.le ?_
    rwa [F'.coord_coordInv j hmem.1]
  have hoffset : ∀ i, ConeSetup.offset F' (σ i) (p', a + l • z) =
      l • ConeSetup.offset F i (p, z) := fun i => by
    simp only [ConeSetup.offset, h.place_eq, add_sub_add_left_eq_sub, ← smul_sub, map_smul]
  have hnear : ∀ i, X'.IsNear (σ i) (p', a + l • z) ↔ X.IsNear i (p, z) := fun i => by
    simp only [ConeSetup.IsNear, hoffset, hr, norm_smul, Real.norm_of_nonneg h.pos.le,
      mul_lt_mul_iff_right₀ h.pos]
  by_cases hn : ∃ i, X.IsNear i (p, z)
  · obtain ⟨i, hi⟩ := hn
    set u := spin (Tw i) (X.radius i) (p, ConeSetup.offset F i (p, z))
    have hu : ‖u‖ ≤ X.radius i p := by rw [norm_spin]; exact le_of_lt hi
    have hs : X'.straightMap (σ i) (p', a + l • z) = X.straightMap i (p, z) := by
      have hwt : straightWeight (X'.radius (σ i)) (p', l • u) =
          straightWeight (X.radius i) (p, u) := by
        simp only [straightWeight, hr, norm_smul, Real.norm_of_nonneg h.pos.le]
        rw [show 4 * (l * ‖u‖) = l * (4 * ‖u‖) by ring, mul_div_mul_left _ _ h.pos.ne']
      have hG := h.chartMap_eq i ((X.isRadius' i).mem p u hu) (hball i u hu)
        (hc i _ (by linarith [((X.isRadius' i).small p u hu).1]))
      simp only [ConeSetup.straightMap, hoffset,
        spin_smul_eq (hT i).1 (hT i).2 h.pos (hr i), straight]
      rw [hwt, hG, h.linearPart_eq i]
    have hnorm : ‖‖X.straightMap i (p, z)‖⁻¹ • X.straightMap i (p, z)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (X.straightMap_ne_zero hi (ho i)))]
    rw [X'.coneMap_of_near ((hnear i).2 hi), X.coneMap_of_near hi, hs]
    exact hc i _ (by linarith)
  · have hn' := not_exists.1 hn
    have hfar : ∀ j, ¬ X'.IsNear j (p', a + l • z) := fun j hj => by
      by_cases hjr : j ∈ range σ
      · obtain ⟨i, rfl⟩ := hjr
        exact hn' i ((hnear i).1 hj)
      · exact hnot j hjr (hy' ▸ (X'.view_of_near hj).1)
    rw [X.coneMap_of_far hn', X'.coneMap_of_far hfar, hy']
    by_cases hcd : ∃ i, (p, y) ∈ collarDom F X.width i
    · obtain ⟨i, hi⟩ := hcd
      set x := F.coordInv i (p, y)
      have ex : F.coord i (p, x) = y := F.coord_coordInv i hi.1
      have hx : x ≠ 0 := IsCollarWidth.coordInv_ne_zero hi fun e => by
        refine X.bent_ne_middle ho i ?_
        rw [ConeSetup.bent, dif_neg hn]
        exact e
      have hlt : ‖x‖ < 1 + 2 * X.width p := hi.2
      have ey : F'.coord (σ i) (p', x) = φ y := by rw [hc i x hlt.le, ex]
      have hlt' : ‖x‖ < 1 + 2 * X'.width p' := hw ▸ hlt
      have hmem : (p', φ y) ∈ collarDom F' X'.width (σ i) := ey ▸ X'.isWidth'.coord_mem hlt'
      rw [X.isWidth'.collapse_eq hi, X'.isWidth'.collapse_eq hmem]
      show F'.coord (σ i) (p', radialPush X'.width (p', F'.coordInv (σ i) (p', φ y))) =
        φ (F.coord i (p, radialPush X.width (p, x)))
      rw [← ey, F'.coordInv_coord _ (X'.isWidth'.mem _ p' x hlt'.le).1,
        show radialPush X'.width (p', x) = radialPush X.width (p, x) by simp only [radialPush, hw],
        hc i _ (X.isWidth'.norm_push_lt hlt hx).le]
    · rw [X.isWidth'.collapse_of_far (IsCollarWidth.notMem_innerCollar hcd),
        X'.isWidth'.collapse_of_far (IsCollarWidth.notMem_innerCollar ?_)]
      rintro ⟨j, hj⟩
      by_cases hjr : j ∈ range σ
      · obtain ⟨i, rfl⟩ := hjr
        set x := F'.coordInv (σ i) (p', φ y)
        have hlt : ‖x‖ < 1 + 2 * X.width p := hw ▸ hj.2
        have e : φ (F.coord i (p, x)) = φ y := by
          rw [← hc i x hlt.le]
          exact F'.coord_coordInv _ hj.1
        have e' := h.injOn (mem_closedBall_zero_iff.2 (X.isWidth'.mem i p x hlt.le).2.le)
          (mem_closedBall_zero_iff.2 hy) e
        exact hcd ⟨i, e' ▸ X.isWidth'.coord_mem hlt⟩
      · exact hnot j hjr hj

end BallFrame.IsSimilarOn

end Lasagna.GlTwo

end
