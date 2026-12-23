/-
The balls inside the 0-handle and the standard fillings cut along their spheres.
-/
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Lasagna.HandleBall
import Canon.Lemmas.Lasagna.TwoHandle.FramesAt
import Canon.Lemmas.Lasagna.TwoHandle.HandleChart

/-!
# Standard fillings and the balls inside the 0-handle

For `0 < r < 1` the map `p ↦ g (r • p)` is a ball.  A standard filling meets it exactly in the
image of its diagram, and a filling which agrees with a standard one off the open ball and has
its input balls inside is standard.

## Main results

* `Lasagna.IsHandleMaps.isLocalDiffeomorphAt_ball`: the 0-handle inside.
* `Lasagna.IsHandleMaps.exists_innerBall`: the ball.
* `Lasagna.HandleChart.IsStandard.inter_image`: the part inside is the diagram.
* `Lasagna.HandleChart.IsStandard.exists_of_agree`: changes inside the ball keep standardness.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {T : Knot.Tube L}

/-- The disc coordinate of a strand lies in the open unit disc. -/
theorem Strand.norm_point_lt {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) : ‖a.point‖ < 1 := by
  have h : ∀ j, |copyRadius j| < 1 := fun j => by
    rw [abs_of_pos (Strand.copyRadius_pos j)]
    unfold copyRadius
    rw [div_lt_one (by positivity)]
    linarith
  rcases a with ⟨i, x | x⟩ <;> simp [Strand.point, h]

omit [T2Space W] in
/-- The map of the 0-handle is a local diffeomorphism at the points of the open ball. -/
theorem IsHandleMaps.isLocalDiffeomorphAt_ball (h : IsHandleMaps o T g η)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ g p := by
  obtain ⟨φ, -, -, hg, -, hpres⟩ := h
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨A, hA, -⟩ := hpres p (mem_ball_zero_iff.2 hp)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with q hq
    have hq' : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \
        ⋃ i, Subtype.val '' T.boundaryTorus i := by
      refine ⟨ball_subset_closedBall hq, fun hc => ?_⟩
      obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hc
      exact (mem_ball_zero_iff.1 hq).ne (hx ▸ norm_eq_of_mem_sphere x)
    exact (hg q hq').1.contMDiffAt
      (mem_of_superset (isOpen_ball.mem_nhds hq) ball_subset_closedBall)
  · rw [show ⇑(mfderiv (𝓡 4) (𝓡∂ 4) g p) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective

omit [T2Space W] in
/-- **The ball of radius `r` inside the 0-handle.** -/
theorem IsHandleMaps.exists_innerBall (h : IsHandleMaps o T g η) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ b : Ball o, b.toFun = fun p => g (r • p) := by
  obtain ⟨b, hb⟩ := exists_ball_smul h hr.1 hr.2
  exact ⟨b, funext hb⟩

omit [T2Space W] in
/-- Tangent vectors over the closed unit ball are determined by their images under a ball. -/
theorem Ball.injOn_tangentMap (b : Ball o) :
    InjOn (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)
      {v | v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} := by
  obtain ⟨U, V, f, -, hcU, -, -, -, -, -, -, -, -, hfb, -⟩ := b.exists_inverse
  intro v hv w hw e
  rw [← hfb v (hcU hv), ← hfb w (hcU hw), e]

omit [T2Space W] in
/-- Points of the closed unit ball are determined by their images under a ball. -/
theorem Ball.injOn_closedBall (b : Ball o) :
    InjOn b.toFun (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨U, -, hcU, -, hinj, -⟩ := b.exists_open'
  exact hinj.mono hcU

namespace HandleChart

variable (H : HandleChart o g η T) {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}

omit [T2Space W] in
/-- The discs meet the ball only in the image of the cable. -/
theorem mem_cable_of_mem_coreCarrier (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : g (r • p) ∈ H.coreCarrier k r) :
    ∃ q ∈ (cable T k).carrier, (q : EuclideanSpace ℝ (Fin 4)) = p := by
  obtain ⟨a, w, hw, e⟩ := hx
  have hpn : ‖r • p‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hp)
  have hz : ‖a.point‖ < 1 := a.norm_point_lt
  have hw1 : 1 ≤ ‖w‖ := by
    by_contra hw1
    exact H.notMem_ball' a.1 w a.point (not_le.1 hw1).le hz
      (e ▸ mem_image_of_mem g (mem_ball_zero_iff.2 (hpn.trans_lt hr.2)))
  rw [H.eq_radial' a.1 w a.point hw1 (by linarith [hr.1]) hz] at e
  have hn : ‖(2 - ‖w‖) • (T a.1 (Complex.arg w, a.point) : EuclideanSpace ℝ (Fin 4))‖ = 2 - ‖w‖ := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hr.1])]
  have e' := h.injOn_ball (mem_closedBall_zero_iff.2 (hpn.trans hr.2.le))
    (mem_closedBall_zero_iff.2 (by rw [hn]; linarith)) e
  have hwr : 2 - ‖w‖ = r := le_antisymm (hn ▸ e' ▸ hpn) (by linarith)
  rw [hwr] at e'
  refine ⟨T a.1 (Complex.arg w, a.point), ⟨_, ⟨a, a.direction * Complex.arg w, 1, one_pos, rfl⟩, ?_⟩,
    (smul_right_injective _ hr.1.ne' e').symm⟩
  show T a.1 (a.direction * (a.direction * Complex.arg w), a.point) = _
  rw [← mul_assoc, show a.direction * a.direction = 1 by
    rcases a.direction_eq with hd | hd <;> simp [hd], one_mul]

variable {H} {ι : Type} [Finite ι] {Ls : ι → SphereLink} {D : Diagram Ls (cable T k)}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- **A standard filling meets the ball in the image of its diagram.** -/
theorem IsStandard.inter_image (hF : H.IsStandard r D F) (h : IsHandleMaps o T g η) {b : Ball o}
    (hb : b.toFun = fun p => g (r • p)) :
    F.surface.carrier ∩ b.image = b.toFun '' D.surface.carrier ∧
      {q | q ∈ F.surface.frames ∧ q.1.proj ∈ b.image} =
        Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) ''
          D.surface.frames ∧
      {v | v ∈ F.surface.normal ∧ v.proj ∈ b.image} =
        tangentMap (𝓡 4) (𝓡∂ 4) b.toFun '' D.surface.normal := by
  obtain ⟨hr, -, hc, hf, hn⟩ := hF
  obtain ⟨U, V, -, hU, hcU, -, -, -, -, -, -, hbd, -⟩ := b.exists_inverse
  obtain ⟨U', hU', hcU', hbs, hbi, hbp, hbint⟩ := b.exists_open'
  rw [← hb] at hc hf hn
  have hDU : D.surface.carrier ⊆ U' := D.carrier_subset'.trans hcU'
  have hci : F.surface.carrier ∩ b.image = b.toFun '' D.surface.carrier := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨hx, p, hp, rfl⟩
      rw [hc] at hx
      rcases hx with hx | hx
      · rw [hb] at hx
        obtain ⟨q, hq, rfl⟩ := H.mem_cable_of_mem_coreCarrier h hr hp hx
        have : Ball.standard.sphereMap q ∈ D.surface.carrier ∩ range Ball.standard.sphereMap :=
          D.crosses_standard'.1 ▸ mem_image_of_mem _ hq
        exact mem_image_of_mem _ this.1
      · exact hx
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨hc ▸ Or.inr (mem_image_of_mem _ hp), mem_image_of_mem _ (D.carrier_subset' hp)⟩
  obtain ⟨S, hSc, -, hSf, hSn⟩ := D.surface.exists_image hU'.uniqueMDiffOn hDU hbs (hbi.mono hDU)
    fun x hx => by
      rw [mfderivWithin_of_isOpen hU' (hDU hx)]
      obtain ⟨A, hA, -⟩ := hbp x (hDU hx)
      rw [show ⇑(mfderiv (𝓡 4) (𝓡∂ 4) b.toFun x) = ⇑A from funext fun v => (hA v).symm]
      exact A.injective
  have hw : ∀ u : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)), u.proj ∈ U' →
      tangentMapWithin (𝓡 4) (𝓡∂ 4) b.toFun U' u = tangentMap (𝓡 4) (𝓡∂ 4) b.toFun u := fun u hu =>
    tangentMapWithin_eq_tangentMap (hU'.uniqueMDiffWithinAt hu)
      ((hbs.contMDiffAt (hU'.mem_nhds hu)).mdifferentiableAt (by simp))
  have hSf' : S.frames = Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)
      (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) '' D.surface.frames :=
    hSf.trans (image_congr fun q hq => Prod.ext
      (hw _ (hDU (D.surface.proj_mem_carrier_of_mem_frames hq).1))
      (hw _ (hDU (D.surface.proj_mem_carrier_of_mem_frames hq).2)))
  have hSn' : S.normal = tangentMap (𝓡 4) (𝓡∂ 4) b.toFun '' D.surface.normal :=
    hSn.trans (image_congr fun v hv => hw _ (hDU (D.surface.proj_mem_carrier_of_mem_normal hv)))
  refine ⟨hci, subset_antisymm ?_ ?_, subset_antisymm ?_ ?_⟩
  · rintro q ⟨hq, hqb⟩
    rw [← hSf']
    refine Surface.mem_frames_of_subset (hSf' ▸ hf ▸ subset_union_right) hq ?_
    rw [hSc, ← hci]
    exact ⟨(F.surface.proj_mem_carrier_of_mem_frames hq).1, hqb⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hf ▸ Or.inr (mem_image_of_mem _ hq),
      mem_image_of_mem _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).1)⟩
  · rintro v ⟨hv, hvb⟩
    rw [← hSn']
    refine Surface.mem_normal_of_subset (hSn' ▸ hn ▸ subset_union_right) hv ?_
    rw [hSc, ← hci]
    exact ⟨F.surface.proj_mem_carrier_of_mem_normal hv, hvb⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hn ▸ Or.inr (mem_image_of_mem _ hv),
      mem_image_of_mem _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv))⟩

variable {ι' : Type} [Finite ι'] {Ls' : ι' → SphereLink}
  {F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls'}

/-- **Changes inside the ball keep standardness**: a filling which agrees with a standard one
off the open ball and has its input balls inside is standard. -/
theorem IsStandard.exists_of_agree (hF : H.IsStandard r D F) (h : IsHandleMaps o T g η)
    {b : Ball o} (hb : b.toFun = fun p => g (r • p))
    (hin : ∀ j, (F'.ball j).image ⊆ b.toFun '' Metric.ball 0 1)
    (hc : F'.surface.carrier \ b.toFun '' Metric.ball 0 1 =
      F.surface.carrier \ b.toFun '' Metric.ball 0 1)
    (hf : ∀ q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W,
      q.1.proj ∉ b.toFun '' Metric.ball 0 1 → (q ∈ F'.surface.frames ↔ q ∈ F.surface.frames))
    (hn : ∀ v : TangentBundle (𝓡∂ 4) W,
      v.proj ∉ b.toFun '' Metric.ball 0 1 → (v ∈ F'.surface.normal ↔ v ∈ F.surface.normal)) :
    ∃ D' : Diagram Ls' (cable T k), H.IsStandard r D' F' := by
  obtain ⟨hFc, hFf, hFn⟩ := hF.inter_image h hb
  obtain ⟨hr, -, hFc', hFf', hFn'⟩ := hF
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [← hb] at hFc' hFf' hFn'
  have hout : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      b.sphereMap p ∉ b.toFun '' Metric.ball 0 1 := fun p ⟨q, hq, e⟩ => by
    have := b.injOn_closedBall (ball_subset_closedBall hq) (sphere_subset_closedBall p.2) e
    exact (mem_ball_zero_iff.1 hq).ne (this ▸ norm_eq_of_mem_sphere p)
  have hK : F'.surface.Crosses b (cable T k) := by
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · have e : ∀ X : Set W, X ∩ range b.sphereMap = (X \ b.toFun '' Metric.ball 0 1) ∩ range b.sphereMap :=
        fun X => by
          ext x
          exact ⟨fun ⟨hx, p, hp⟩ => ⟨⟨hx, hp ▸ hout p⟩, p, hp⟩, fun ⟨hx, hp⟩ => ⟨hx.1, hp⟩⟩
      rw [e, hc, ← e]
      ext x
      constructor
      · rintro ⟨hx, p, rfl⟩
        obtain ⟨q, hq, e'⟩ := (hFc.subset ⟨hx, mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩)
        obtain rfl : q = p := b.injOn_closedBall (D.carrier_subset' hq)
          (sphere_subset_closedBall p.2) e'
        have : Ball.standard.sphereMap p ∈ Ball.standard.sphereMap '' (cable T k).carrier :=
          D.crosses_standard'.1 ▸ ⟨hq, mem_range_self p⟩
        obtain ⟨p', hp', e''⟩ := this
        exact ⟨p', hp', by rw [Subtype.ext (e'' : (p' : EuclideanSpace ℝ (Fin 4)) = p)]⟩
      · rintro ⟨p, hp, rfl⟩
        have : Ball.standard.sphereMap p ∈ D.surface.carrier ∩ range Ball.standard.sphereMap :=
          D.crosses_standard'.1 ▸ mem_image_of_mem _ hp
        exact ⟨(hFc.symm.subset (mem_image_of_mem _ this.1)).1, mem_range_self p⟩
    · obtain ⟨a, ha, hfr⟩ := D.crosses_standard'.2.1 v hv
      refine ⟨a, ha, (hf _ (hout v.proj)).2 ?_⟩
      have := hFf'.symm.subset (Or.inr (mem_image_of_mem (Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)
        (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)) hfr))
      convert this using 1
      refine Prod.ext ?_ ?_
      · show _ = tangentMap (𝓡 4) (𝓡∂ 4) b.toFun (⟨(v.proj : EuclideanSpace ℝ (Fin 4)),
          mfderiv (𝓡 4) (𝓡 4) _root_.id (v.proj : EuclideanSpace ℝ (Fin 4)) a⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
        rw [mfderiv_id]
        rfl
      · exact tangentMap_comp_at v (b.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
          ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
            (m := ∞)).mdifferentiableAt (by simp))
    · rintro _ ⟨v, hv, rfl⟩
      refine (hn _ (hout v.proj)).2 ?_
      have := hFn'.symm.subset (Or.inr (mem_image_of_mem (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)
        (D.crosses_standard'.2.2 (mem_image_of_mem _ hv))))
      convert this using 1
      exact tangentMap_comp_at v (b.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
        ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
          (m := ∞)).mdifferentiableAt (by simp))
  obtain ⟨D', hb', hc', hf', hn'⟩ := F'.exists_diagram_of_crosses b (cable T k)
    (fun x hx => by simp [OrientedFramedLink.empty, OrientedFramedLink.carrier] at hx) hin hK
  refine ⟨D', hr, fun j p hp => by rw [hb' j p hp, hb], ?_, ?_, ?_⟩
  · rw [← hb, hc']
    ext x
    by_cases hx : x ∈ b.toFun '' Metric.ball 0 1
    · refine ⟨fun hx' => Or.inr ⟨hx', image_mono ball_subset_closedBall hx⟩, ?_⟩
      rintro (hx' | hx')
      · obtain ⟨p, hp, rfl⟩ := hx
        rw [hb] at hx'
        obtain ⟨q, -, rfl⟩ := H.mem_cable_of_mem_coreCarrier h hr (ball_subset_closedBall hp) hx'
        exact absurd (norm_eq_of_mem_sphere q) (mem_ball_zero_iff.1 hp).ne
      · exact hx'.1
    · have e : x ∈ F'.surface.carrier ↔ x ∈ F.surface.carrier := by
        simpa [hx] using Set.ext_iff.1 hc x
      refine ⟨fun hx' => ?_, ?_⟩
      · rcases hFc' ▸ e.1 hx' with h' | ⟨p, hp, rfl⟩
        · exact Or.inl h'
        · exact Or.inr ⟨hx', mem_image_of_mem _ (D.carrier_subset' hp)⟩
      · rintro (hx' | hx')
        · exact e.2 (hFc' ▸ Or.inl hx')
        · exact hx'.1
  · rw [← hb, hf']
    ext q
    by_cases hq : q.1.proj ∈ b.toFun '' Metric.ball 0 1
    · refine ⟨fun hq' => Or.inr ⟨hq', image_mono ball_subset_closedBall hq⟩, ?_⟩
      rintro (hq' | hq')
      · obtain ⟨a, w, u, v, hw, -, rfl⟩ := hq'
        obtain ⟨p, hp, e⟩ := hq
        have hmem : g (r • p) ∈ H.coreCarrier k r := ⟨a, w, hw, by rw [← congrFun hb p]; exact e⟩
        obtain ⟨p', -, rfl⟩ := H.mem_cable_of_mem_coreCarrier h hr (ball_subset_closedBall hp) hmem
        exact absurd (norm_eq_of_mem_sphere p') (mem_ball_zero_iff.1 hp).ne
      · exact hq'.1
    · refine ⟨fun hq' => ?_, ?_⟩
      · rcases hFf' ▸ (hf q hq).1 hq' with h' | ⟨p, hp, rfl⟩
        · exact Or.inl h'
        · exact Or.inr ⟨hq', mem_image_of_mem _ (D.carrier_subset'
            (D.surface.proj_mem_carrier_of_mem_frames hp).1)⟩
      · rintro (hq' | hq')
        · exact (hf q hq).2 (hFf' ▸ Or.inl hq')
        · exact hq'.1
  · rw [← hb, hn']
    ext v
    by_cases hv : v.proj ∈ b.toFun '' Metric.ball 0 1
    · refine ⟨fun hv' => Or.inr ⟨hv', image_mono ball_subset_closedBall hv⟩, ?_⟩
      rintro (hv' | hv')
      · obtain ⟨a, w, hw, rfl⟩ := hv'
        obtain ⟨p, hp, e⟩ := hv
        have hmem : g (r • p) ∈ H.coreCarrier k r := ⟨a, w, hw, by rw [← congrFun hb p]; exact e⟩
        obtain ⟨p', -, rfl⟩ := H.mem_cable_of_mem_coreCarrier h hr (ball_subset_closedBall hp) hmem
        exact absurd (norm_eq_of_mem_sphere p') (mem_ball_zero_iff.1 hp).ne
      · exact hv'.1
    · refine ⟨fun hv' => ?_, ?_⟩
      · rcases hFn' ▸ (hn v hv).1 hv' with h' | ⟨p, hp, rfl⟩
        · exact Or.inl h'
        · exact Or.inr ⟨hv', mem_image_of_mem _ (D.carrier_subset'
            (D.surface.proj_mem_carrier_of_mem_normal hp))⟩
      · rintro (hv' | hv')
        · exact (hn v hv).2 (hFn' ▸ Or.inl hv')
        · exact hv'.1

end HandleChart

end Lasagna

end
