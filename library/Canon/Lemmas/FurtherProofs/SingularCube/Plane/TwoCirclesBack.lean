/-
A saddle between two circles in the plane and the way back.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.CubeSurface
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.CubeBases
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleBack
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleSurface
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SurfaceBack

/-!
# A saddle between two circles and the way back

A diagram with two edges has a crossing whose two resolutions consist of two circles and of one
circle.  In the cube of its resolutions over the plane, the saddle from the two circles to the one
circle and the way back have a map which is not zero.

## Main results

* `FurtherProofs.SingularCube.IsPlaneResolution.exists_isJordanCurve`: the circles.
* `FurtherProofs.SingularCube.SaddleCube.IsShownBy.exists_isMap_ne_zero`
-/

open Set Filter Function Metric Diagram Jordan
open scoped Topology

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- A diagram with two edges, which lie on two circles of the resolution `v` and on one circle of
the resolution `w`. -/
theorem IsPlaneResolution.exists_isJordanCurve {o : ℂ → ℝ} {P : PD} {V S : P.mirror.Edge → Set ℂ}
    {f : (Fin P.numCrossings → Fin 2) → ℂ → ℝ} {W : Fin P.numCrossings → Set ℂ}
    (h : IsPlaneResolution o P V S f W) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    {v w : Fin P.numCrossings → Fin 2} {e e' : P.mirror.Edge} (he : ∀ d, d = e ∨ d = e')
    (hv : P.mirror.circleOf (mirrorState v) e ≠ P.mirror.circleOf (mirrorState v) e')
    (hw : P.mirror.circleOf (mirrorState w) e = P.mirror.circleOf (mirrorState w) e') :
    IsJordanCurve (f w ⁻¹' {0}) ∧ ∃ (a b : Set ℂ) (p q : ℂ), IsJordanCurve a ∧ IsJordanCurve b ∧
      Disjoint a b ∧ f v ⁻¹' {0} = a ∪ b ∧ p ∈ a ∧ q ∈ b ∧ (∀ᶠ z in 𝓝 p, f v z = 0 ↔ f w z = 0) ∧
        ∀ᶠ z in 𝓝 q, f v z = 0 ↔ f w z = 0 := by
  have heq {u d C D} (hC : IsCircleOf (f u ⁻¹' {0}) C) (hD : IsCircleOf (f u ⁻¹' {0}) D)
      (hdC : S d ⊆ C) (hdD : S d ⊆ D) : C = D := by
    obtain ⟨z, hz⟩ := (h.areMarked u).nonempty d
    exact (hC.eq_or_disjoint hD).resolve_right (not_disjoint_iff.2 ⟨z, hdC hz, hdD hz⟩)
  have hmem {u z} (hz : f u z = 0) : ∃ C, IsCircleOf (f u ⁻¹' {0}) C ∧ z ∈ C ∧
      (S e ⊆ C ∨ S e' ⊆ C) := by
    obtain ⟨C, hC, hzC⟩ := (h.isPicture u).exists_isCircleOf ho hz
    obtain ⟨d, hd⟩ := (h.areMarked u).exists_point hC
    rcases he d with rfl | rfl
    exacts [⟨C, hC, hzC, .inl hd⟩, ⟨C, hC, hzC, .inr hd⟩]
  have hnear {d z} (hz : z ∈ S d) : ∀ᶠ y in 𝓝 z, f v y = 0 ↔ f w y = 0 := by
    filter_upwards [((h.areMarked v).isOpen d).mem_nhds ((h.areMarked v).inter_eq d ▸ hz).2]
      with y hy
    have h1 (u) : f u y = 0 ↔ y ∈ S d := by
      rw [← (h.areMarked u).inter_eq d]
      exact (and_iff_left hy).symm
    exact (h1 v).trans (h1 w).symm
  obtain ⟨a, ha, hea⟩ := (h.areMarked v).exists_circle e
  obtain ⟨b, hb, heb⟩ := (h.areMarked v).exists_circle e'
  obtain ⟨c, hc, hec⟩ := (h.circleOf_eq_iff w _ _).1 hw
  obtain ⟨hec, hec'⟩ := union_subset_iff.1 hec
  obtain ⟨p, hp⟩ := (h.areMarked v).nonempty e
  obtain ⟨q, hq⟩ := (h.areMarked v).nonempty e'
  refine ⟨?_, a, b, p, q, ha.isJordanCurve, hb.isJordanCurve,
    (ha.eq_or_disjoint hb).resolve_left ?_, subset_antisymm (fun z hz => ?_)
      (union_subset ha.subset hb.subset), hea hp, heb hq, hnear hp, hnear hq⟩
  · convert hc.isJordanCurve using 1
    refine subset_antisymm (fun z hz => ?_) hc.subset
    obtain ⟨C, hC, hzC, h1⟩ := hmem hz
    exact (h1.elim (fun h1 => heq hC hc h1 hec) fun h1 => heq hC hc h1 hec') ▸ hzC
  · rintro rfl
    exact hv ((h.circleOf_eq_iff v _ _).2 ⟨a, ha, union_subset hea heb⟩)
  · obtain ⟨C, hC, hzC, h1⟩ := hmem hz
    exact h1.imp (fun h1 => heq hC ha h1 hea ▸ hzC) fun h1 => heq hC hb h1 heb ▸ hzC

/-- **A saddle between two circles and the way back** have a map which is not zero.  The saddle lies
in the ball `i` of a cube over the plane. -/
theorem SaddleCube.IsShownBy.exists_isMap_ne_zero {P : PD} {X : SaddleCube P.numCrossings}
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {g : ℂ → ℝ} {b : P.Crossing → ℂ → ℝ}
    {κ : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : X.IsShownBy id id K g b κ)
    {o : ℂ → ℝ} (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {V S W}
    (hP : IsPlaneResolution o P V S (fun v => saddlePicture g b (resolutionTime v)) W)
    {U L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {T : LinkGroups U L₀}
    (hκ : IsChartOff U κ) (hK : IsLink U L₀ K) (hKκ : Disjoint K (range κ))
    (hT : ∀ {f}, IsPicture o f → Nontrivial (T.Group (planeLink κ K (f ⁻¹' {0}))))
    {u : P.Crossing → Fin 2} {i : P.Crossing} (hu : u i = 0)
    (hU : Disjoint (X.ball i '' closedBall 0 2) U) {e e' : P.mirror.Edge}
    (he : ∀ d, d = e ∨ d = e')
    (h1 : P.mirror.circleOf (mirrorState (update u i 1)) e ≠
      P.mirror.circleOf (mirrorState (update u i 1)) e')
    (h0 : P.mirror.circleOf (mirrorState u) e = P.mirror.circleOf (mirrorState u) e')
    {a a' s s' : ℝ} (has : a < s) (hss' : s + 1 < s') (hsa' : s' + 1 < a') :
    ∃ D n, T.IsMap D a a' (X.link (raise _ (update u i 1))).link.carrier
        (X.link (raise _ (update u i 1))).link.carrier n ∧ n ≠ 0 ∧
      (∀ t, ∀ y ∉ X.ball i '' closedBall 0 1,
        (t, y) ∈ D ↔ y ∈ (X.link (raise _ (update u i 1))).link.carrier) ∧
      ∀ t q, ‖q‖ ≤ 1 →
        ((t, X.ball i q) ∈ D ↔ turnEquation 1 (min (t - s) (s' + 1 - t), q) = 0) := by
  have hcar (v) := h.carrier_eq hκ.injective hKκ v
  have hL (v) : IsLink U L₀ (X.link (raise _ v)).link.carrier :=
    (hcar v).symm ▸ hκ.isLink_planeLink hK hKκ ho (hP.isPicture v)
  set v := raise P.numCrossings (update u i 1)
  set w := raise P.numCrossings u
  have hvi : v i = 1 := congrArg Fin.castSucc (update_self i 1 u)
  have hwi : w i = 0 := congrArg Fin.castSucc hu
  have hsurf {a b : ℝ} (ha : a < 0) (hb : 1 < b) :=
    X.isSaddleCube.exists_isSurface (v := v) (w := w) (i := i) (j := 1) (by rw [hvi]; rfl)
      (by rw [hwi]; rfl) (fun k hk => congrArg Fin.castSucc (update_of_ne hk 1 u)) hU
      (fun y hy => (hL u).mem_iff hy) (a := a) (b := b) (by linarith) (by linarith)
  obtain ⟨D, hD, hDw, hDi⟩ := hsurf (neg_one_lt_zero) one_lt_two
  have hS (a b : ℝ) (ha : a < 0) (hb : 1 < b) :
      IsSurface U L₀ D a b (X.link v).link.carrier (X.link w).link.carrier := by
    obtain ⟨D', hD', h2, h3⟩ := hsurf ha hb
    convert hD'
    ext ⟨t, y⟩
    by_cases hy : y ∈ X.ball i '' closedBall 0 1
    · obtain ⟨q, hq, rfl⟩ := hy
      have hq := mem_closedBall_zero_iff.1 hq
      exact (hDi t q hq).trans (h3 t q hq).symm
    · exact (hDw t y hy).trans (h2 t y hy).symm
  have hDv (t) (y) (hy : y ∉ X.ball i '' closedBall 0 1) :
      (t, y) ∈ D ↔ y ∈ (X.link v).link.carrier :=
    (hDw t y hy).trans ((hDw (-1) y hy).symm.trans (hD.eventually_left.self_of_nhds y))
  have hDκ (t q) := h.mem_iff_of_saddle hκ.injective u i (t := t) (S := {y | (t, y) ∈ D}) (hDw t)
    (hDi t) q
  simp only [saddlePicture_update g b hu, mem_ofPred] at hDκ
  have hDL (t) (y) (hy : y ∉ range κ) : (t, y) ∈ D ↔ y ∈ (X.link v).link.carrier := by
    have h2 (s) (hyb : y ∈ X.ball i '' closedBall 0 1) : (s, y) ∉ D := by
      obtain ⟨q, hq, rfl⟩ := hyb
      have hq := mem_closedBall_zero_iff.1 hq
      have h2 := h.turnEquation_iff (fun _ => s) i (hq.trans one_le_two)
      rw [hDi s q hq]
      refine fun h3 => ?_
      obtain ⟨z, -, hz⟩ := h2.1 h3
      exact hy ⟨_, hz⟩
    by_cases hyb : y ∈ X.ball i '' closedBall 0 1
    · exact iff_of_false (h2 t hyb) fun h3 => h2 _ hyb ((hD.eventually_left.self_of_nhds y).2 h3)
    · exact hDv t y hyb
  obtain ⟨hc, A, B, p, q, hA, hB, hAB, h2, hp, hq, hpz, hqz⟩ :=
    hP.exists_isJordanCurve ho he h1 h0
  have hch := isChange_planeLink hκ.injective hKκ (hP.isPicture (update u i 1)) (hP.isPicture u)
  have hcv : (X.link v).link.carrier = _ := hcar (update u i 1)
  have hcw : (X.link w).link.carrier = _ := hcar u
  rw [← hcv, ← hcw] at hch
  obtain ⟨n, n₁, n₂, hn, hn₁, hn₂, r, hr⟩ := LinkGroups.exists_isMap_back (T := T) hκ hch
    (hP.le_or_le u i hu) hDκ hDL hS hc.isPreconnected (z := p) (h2.superset (.inl hp))
    (hpz.self_of_nhds.1 (h2.superset (.inl hp))) has hss' hsa'
  refine ⟨_, n, hn, fun hn0 => ?_, fun t y hy => hDv _ y hy, fun t q hq => hDi _ q hq⟩
  have key {L L' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      (hL : L = planeLink κ K (saddlePicture g b (resolutionTime (update u i 1)) ⁻¹' {0}))
      (hL' : L' = planeLink κ K (saddlePicture g b (resolutionTime u) ⁻¹' {0}))
      {n₁ : T.Group L →+ T.Group L'} {n₂ : T.Group L' →+ T.Group L} (hn₁ : T.IsGrowth κ _ _ n₁)
      (hn₂ : T.IsGrowth κ _ _ n₂) : n₂.comp n₁ ≠ 0 := by
    subst hL hL'
    exact hn₁.comp_ne_zero hκ hK hKκ ho hT (hP.isPicture _) (hP.isPicture _) (hP.le_or_le u i hu) hA
      hB hc hAB h2 hp hq hpz hqz hn₂
  exact key hcv hcw hn₁ hn₂ (AddMonoidHom.ext fun x => (hr x).trans (by simp [hn0]))

end FurtherProofs.SingularCube
