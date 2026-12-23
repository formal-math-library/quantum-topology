/-
The cores of a cable next to a born sphere: a standard filling.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.Shell
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Surface
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Twist
import Canon.Lemmas.Lasagna.TwoHandle.Standard

/-!
# Cores next to a born sphere

The cores of radius `r / 2` of a cable and the born sphere of a component make one filling.  It is
standard of radius `r` for the cable with a further pair, and its diagram consists of the old
cylinders and the straightened born annulus.

## Main results

* `Lasagna.HandleChart.exists_bornFilling`: **the filling and its diagram**.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Lasagna.HandleChart

open BornSphere

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}

omit [T2Space W] in
/-- The born sphere misses the discs through the old points. -/
theorem disjoint_coreCarrier_bornCarrier (hr : r ∈ Ioo (0 : ℝ) 1) (i : Fin m) {r' : ℝ}
    (hr' : 0 < r') : Disjoint (H.coreCarrier k r') (H.bornCarrier k i r) := by
  rw [disjoint_left]
  rintro _ ⟨a, w, hw, rfl⟩ ⟨q, hq, e⟩
  obtain ⟨rfl, e'⟩ := H.injective' _ _ _ (bornPoint_mem hr hq) _
    (mem_handleDomain (by linarith) a.norm_point_lt) e
  exact bornArc_ne_point k _ hq.2 rfl (congrArg Prod.snd e')

omit [T2Space W] in
/-- The born sphere stays in the interior. -/
theorem bornCarrier_inter_boundary (hr : r ∈ Ioo (0 : ℝ) 1) (i : Fin m) :
    H.bornCarrier k i r ∩ (𝓡∂ 4).boundary W = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x ⟨hx, hb⟩ => by
    obtain ⟨q, hq, rfl⟩ := hx
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (H.isInteriorPoint' i _ (bornPoint_mem hr hq)) hb

omit [T2Space W] in
/-- The born sphere misses the ball of half the radius. -/
theorem notMem_bornCarrier_half (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) (i : Fin m)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ r / 2) : g p ∉ H.bornCarrier k i r := by
  rintro ⟨q, hq, e⟩
  obtain ⟨-, -, hn⟩ := H.radialTube_of_eq h i (bornPoint_mem hr hq) (by linarith [hr.2]) e
  have hd := norm_le_of_bornDepth_le hr.1
    (mem_of_bornLevel_eq_zero hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2
  have hn' : ‖q.1‖ = 2 - ‖p‖ := by
    have : ‖(bornPoint k i q).1‖ = ‖q.1‖ := rfl
    linarith
  linarith [hr.1]

omit [T2Space W] in
/-- The ball of radius `r`, in the chart. -/
theorem innerBall_apply (H : HandleChart o g η T) (h : IsHandleMaps o T g η)
    (hr : r ∈ Ioo (0 : ℝ) 1) {b : Ball o} (hb : b.toFun = fun p => g (r • p)) (j : Fin m) (t : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
      b.toFun (ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4))) = H j (shellArg (r * ρ) t, z) ∧
      tangentMap (𝓡 4) (𝓡∂ 4) b.toFun (radialField ρ (T.parallelField z Complex.I j t)) =
        H.push j (shellArg (r * ρ) t, z) (0, Complex.I) := by
  have h1 : 0 < r * ρ := mul_pos hr.1 (by linarith [hρ.1])
  have h2 : r * ρ < 1 := (mul_le_of_le_one_right hr.1.le hρ.2).trans_lt hr.2
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by linarith [hρ.1])]
    exact hρ.2
  · rw [H.apply_shellArg j h1 h2.le t hz, hb]
    show g (r • ρ • _) = _
    rw [smul_smul]
  · rw [hb]
    exact tangentMap_radialField H h j h1 h2 t hz _

omit [T2Space W] in
/-- A vector of the closed unit ball with the image of a radial field is that field. -/
theorem eq_radialField_of_tangentMap (b : Ball o)
    {v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (hv : v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) {ρ : ℝ}
    {x : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1)
    (e : tangentMap (𝓡 4) (𝓡∂ 4) b.toFun v =
      tangentMap (𝓡 4) (𝓡∂ 4) b.toFun (radialField ρ x)) : v = radialField ρ x := by
  refine b.injOn_tangentMap hv ?_ e
  show ρ • (x.proj : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
  rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (by linarith [hρ.1])]
  exact hρ.2

omit [T2Space W] in
/-- The radial coordinates of a point of a chart in the ball of radius `r`. -/
theorem innerBall_of_eq (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) {b : Ball o}
    (hb : b.toFun = fun p => g (r • p)) (j : Fin m) {w z : ℂ} (hw : ‖w‖ < 2) (hz : ‖z‖ < 1)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (e : H j (w, z) = b.toFun p) :
    r * ‖p‖ = 2 - ‖w‖ ∧ shellArg (r * ‖p‖) w.arg = w ∧
      p = ‖p‖ • (T j (w.arg, z) : EuclideanSpace ℝ (Fin 4)) := by
  rw [hb] at e
  have hrp : ‖r • p‖ = r * ‖p‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1.le]
  obtain ⟨-, he, hn⟩ := H.radialTube_of_eq h j (q := (w, z)) (mem_handleDomain hw hz)
    (hrp ▸ (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hp)).trans_lt hr.2) e
  dsimp only at hn
  rw [hrp] at hn
  refine ⟨by linarith, by rw [show r * ‖p‖ = 2 - ‖w‖ by linarith, shellArg_arg], ?_⟩
  refine smul_right_injective (EuclideanSpace ℝ (Fin 4)) hr.1.ne' ?_
  show r • p = r • (‖p‖ • (T j (w.arg, z) : EuclideanSpace ℝ (Fin 4)))
  rw [← he, smul_smul]
  show (2 - ‖w‖) • (T j (w.arg, z) : EuclideanSpace ℝ (Fin 4)) = _
  rw [show 2 - ‖w‖ = r * ‖p‖ by linarith]

omit [T2Space W] in
/-- The radial coordinates of a point of the born sphere in the ball of radius `r`. -/
theorem innerBall_born_of_eq (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) {b : Ball o}
    (hb : b.toFun = fun p => g (r • p)) (i : Fin m) {q : LevelSheet.Slice} (hq : q ∈ bornSet r)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (e : H i (bornPoint k i q) = b.toFun p) :
    ‖p‖ ∈ Icc (3 / 4 : ℝ) 1 ∧ Real.sin (Real.pi * q.2) = bornBend (4 * (1 - ‖p‖)) ∧
      shellArg (r * ‖p‖) q.1.arg = q.1 ∧
      p = ‖p‖ • (T i (q.1.arg, bornArc k i q.2) : EuclideanSpace ℝ (Fin 4)) := by
  have hd := bornPoint_mem (k := k) (i := i) hr hq
  obtain ⟨e1, e2, e3⟩ := innerBall_of_eq h hr hb i (w := q.1) (mem_ball_zero_iff.1 hd.1)
    (norm_bornArc_lt_one k i hq.2) hp e
  have hle' := norm_le_of_bornDepth_le hr.1
    (mem_of_bornLevel_eq_zero hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2
  refine ⟨⟨by nlinarith [hr.1], mem_closedBall_zero_iff.1 hp⟩, ?_, e2, e3⟩
  have h0 := hq.1
  have hd' : bornDepth r q.1 = 4 * (1 - ‖p‖) := by
    rw [bornDepth, show 2 - ‖q.1‖ = r * ‖p‖ by linarith, mul_div_cancel_left₀ _ hr.1.ne']
  rw [bornLevel, hd', sub_eq_zero] at h0
  exact h0.symm

/-- The straightened annulus lies over the born sphere. -/
theorem mem_bornSet_shellArg (hr : r ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1)
    (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hsin : Real.sin (Real.pi * s) = bornBend (4 * (1 - ρ))) :
    ((shellArg (r * ρ) t, s) : LevelSheet.Slice) ∈ bornSet r := by
  refine ⟨?_, hs⟩
  rw [bornLevel, bornDepth,
    norm_shellArg (by linarith [mul_le_of_le_one_right hr.1.le hρ.2, hr.2]) t, sub_sub_cancel,
    mul_div_cancel_left₀ _ hr.1.ne', hsin, sub_self]

/-- The old cylinders lie over the cores of half the radius. -/
theorem norm_shellArg_le_half (hr : r ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1)
    (t : ℝ) : ‖shellArg (r * ρ) t‖ ≤ 2 - r / 2 := by
  rw [norm_shellArg (by linarith [mul_le_of_le_one_right hr.1.le hρ.2, hr.2]) t]
  nlinarith [hρ.1, hr.1]

/-- The diagram of the cores next to the born sphere: its points. -/
theorem bornFilling_carrier
    (H : HandleChart o g η T) (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) (i : Fin m)
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores (r / 2) C)
    {G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    {D : Diagram (fun _ : Fin 1 => cable T k) (cable T (addPair k i))}
    (hD : H.IsStandard r D G)
    (hSc : G.surface.carrier = C.surface.carrier ∪ H.bornCarrier k i r) :
    D.surface.carrier = strandCylinders T (fun (a : Strand k) _ => a.point) ∪
      straightAnnulus T k i := by
  obtain ⟨hr2, hCb, hCc, hCf, hCn⟩ := id hC
  obtain ⟨b, hb⟩ := h.exists_innerBall hr
  obtain ⟨hDc, -, -⟩ := hD.inter_image h hb
  have hradius : ∀ {p : EuclideanSpace ℝ (Fin 4)} {w : ℂ}, ‖w‖ ≤ 2 - r / 2 →
      p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → r * ‖p‖ = 2 - ‖w‖ →
      ‖p‖ ∈ Icc (1 / 2 : ℝ) 1 := fun {p w} hw hp e =>
    ⟨by nlinarith [hr.1], mem_closedBall_zero_iff.1 hp⟩
  refine Subset.antisymm (fun p hp => ?_) ?_
  · have hpc := D.carrier_subset' hp
    obtain ⟨hx, -⟩ := hDc.symm.subset (mem_image_of_mem _ hp)
    change b.toFun p ∈ G.surface.carrier at hx
    rw [hSc, hCc] at hx
    rcases hx with ⟨a, w, hw, e⟩ | ⟨q, hq, e⟩
    · obtain ⟨e1, -, e3⟩ := innerBall_of_eq h hr hb a.1 (by linarith [hr.1]) a.norm_point_lt hpc
        e.symm
      exact Or.inl ⟨a, _, _, hradius hw hpc e1, e3⟩
    · obtain ⟨h1, h2, -, h4⟩ := innerBall_born_of_eq h hr hb i hq hpc e
      exact Or.inr ⟨_, _, h1, _, hq.2, h2, h4⟩
  · rintro x (⟨a, t, ρ, hρ, rfl⟩ | ⟨t, ρ, hρ, s, hs, hsin, rfl⟩)
    · have hto := innerBall_apply H h hr hb a.1 t hρ a.norm_point_lt
      obtain ⟨y, hy, e⟩ := hDc.subset ⟨hSc.symm.subset (Or.inl (hCc.symm.subset
        ⟨a, _, norm_shellArg_le_half hr hρ t, hto.2.1⟩)), mem_image_of_mem _ hto.1⟩
      exact b.injOn_closedBall (D.carrier_subset' hy) hto.1 e ▸ hy
    · have hto := innerBall_apply H h hr hb i t (ρ := ρ) ⟨by linarith [hρ.1], hρ.2⟩
        (norm_bornArc_lt_one k i hs)
      obtain ⟨y, hy, e⟩ := hDc.subset ⟨hSc.symm.subset (Or.inr
        ⟨_, mem_bornSet_shellArg hr hρ t hs hsin, hto.2.1.symm⟩),
        mem_image_of_mem _ hto.1⟩
      exact b.injOn_closedBall (D.carrier_subset' hy) hto.1 e ▸ hy

/-- The diagram of the cores next to the born sphere: its normal field. -/
theorem bornFilling_normal
    (H : HandleChart o g η T) (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) (i : Fin m)
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores (r / 2) C)
    {G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    {D : Diagram (fun _ : Fin 1 => cable T k) (cable T (addPair k i))}
    (hD : H.IsStandard r D G)
    (hSn : G.surface.normal = C.surface.normal ∪ H.bornNormal k i r) :
    D.surface.normal = strandCylinderField T (fun (a : Strand k) _ => a.point) ∪
      straightField T k i := by
  obtain ⟨hr2, hCb, hCc, hCf, hCn⟩ := id hC
  obtain ⟨b, hb⟩ := h.exists_innerBall hr
  obtain ⟨-, -, hDn⟩ := hD.inter_image h hb
  have hradius : ∀ {p : EuclideanSpace ℝ (Fin 4)} {w : ℂ}, ‖w‖ ≤ 2 - r / 2 →
      p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → r * ‖p‖ = 2 - ‖w‖ →
      ‖p‖ ∈ Icc (1 / 2 : ℝ) 1 := fun {p w} hw hp e =>
    ⟨by nlinarith [hr.1], mem_closedBall_zero_iff.1 hp⟩
  refine Subset.antisymm (fun v hv => ?_) ?_
  · have hvc := D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv)
    obtain ⟨hx, -⟩ := hDn.symm.subset (mem_image_of_mem _ hv)
    change _ ∈ G.surface.normal at hx
    rw [hSn, hCn] at hx
    rcases hx with ⟨a, w, hw, e⟩ | ⟨q, hq, e⟩
    · obtain ⟨e1, e2, -⟩ := innerBall_of_eq h hr hb a.1 (by linarith [hr.1]) a.norm_point_lt hvc
        (congrArg Bundle.TotalSpace.proj e).symm
      have hI := hradius hw hvc e1
      obtain ⟨-, -, e'⟩ := innerBall_apply H h hr hb a.1 w.arg hI a.norm_point_lt
      rw [e2] at e'
      exact Or.inl ⟨a, w.arg, ‖v.proj‖, hI,
        eq_radialField_of_tangentMap b hvc hI (e.trans e'.symm)⟩
    · obtain ⟨h1, h2, h3, -⟩ := innerBall_born_of_eq h hr hb i hq hvc
        (congrArg Bundle.TotalSpace.proj e)
      have hI : ‖v.proj‖ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [h1.1], h1.2⟩
      obtain ⟨-, -, e'⟩ := innerBall_apply H h hr hb i q.1.arg hI (norm_bornArc_lt_one k i hq.2)
      rw [h3] at e'
      have hv' := eq_radialField_of_tangentMap b hvc hI (e.symm.trans e'.symm)
      exact Or.inr ⟨q.1.arg, ‖v.proj‖, h1, q.2, hq.2, h2, hv'⟩
  · rintro x (⟨a, t, ρ, hρ, rfl⟩ | ⟨t, ρ, hρ, s, hs, hsin, rfl⟩)
    · have hto := innerBall_apply H h hr hb a.1 t hρ a.norm_point_lt
      obtain ⟨y, hy, e⟩ := hDn.subset ⟨hSn.symm.subset (Or.inl (hCn.symm.subset
        ⟨a, _, norm_shellArg_le_half hr hρ t, hto.2.2⟩)),
        mem_image_of_mem b.toFun hto.1⟩
      exact eq_radialField_of_tangentMap b
        (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hy)) hρ e ▸ hy
    · have hto := innerBall_apply H h hr hb i t (ρ := ρ) ⟨by linarith [hρ.1], hρ.2⟩
        (norm_bornArc_lt_one k i hs)
      obtain ⟨y, hy, e⟩ := hDn.subset ⟨hSn.symm.subset (Or.inr
        ⟨_, mem_bornSet_shellArg hr hρ t hs hsin, hto.2.2.symm⟩),
        mem_image_of_mem b.toFun hto.1⟩
      exact eq_radialField_of_tangentMap b
        (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hy))
        ⟨by linarith [hρ.1], hρ.2⟩ e ▸ hy

/-- The diagram of the cores next to the born sphere: its ball has radius `1 / 2`. -/
theorem bornFilling_ball
    (H : HandleChart o g η T) (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) (i : Fin m)
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores (r / 2) C)
    {G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    {D : Diagram (fun _ : Fin 1 => cable T k) (cable T (addPair k i))}
    (hD : H.IsStandard r D G) (hball : G.ball = C.ball)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (D.ball 0).toFun p = (1 / 2 : ℝ) • p := by
  obtain ⟨hr2, hCb, hCc, hCf, hCn⟩ := id hC
  obtain ⟨b, hb⟩ := h.exists_innerBall hr
  have hb' : ∀ p, b.toFun p = g (r • p) := congrFun hb
  have h2 : ‖(1 / 2 : ℝ) • p‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 hp]
  refine b.injOn_closedBall (ball_subset_closedBall (D.image_subset' 0 (mem_image_of_mem _ hp)))
    (mem_closedBall_zero_iff.2 h2) ?_
  rw [hb', hb', ← hD.2.1 0 p hp, smul_smul, mul_one_div]
  rw [hball]
  exact hCb p hp

/-- **Cores next to a born sphere.**  A standard filling whose diagram consists of the old
cylinders and the straightened born annulus. -/
theorem exists_bornFilling (H : HandleChart o g η T) (h : IsHandleMaps o T g η)
    (hr : r ∈ Ioo (0 : ℝ) 1) (i : Fin m)
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores (r / 2) C) :
    ∃ (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k)
      (D : Diagram (fun _ : Fin 1 => cable T k) (cable T (addPair k i))),
      H.IsStandard r D G ∧ G.ball = C.ball ∧
      G.surface.carrier = C.surface.carrier ∪ H.bornCarrier k i r ∧
      G.surface.frames = C.surface.frames ∪ H.bornFrames k i r ∧
      G.surface.normal = C.surface.normal ∪ H.bornNormal k i r ∧
      G.surface.boundary = C.surface.boundary ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D.ball 0).toFun p = (1 / 2 : ℝ) • p) ∧
      D.surface.carrier = strandCylinders T (fun (a : Strand k) _ => a.point) ∪
        straightAnnulus T k i ∧
      D.surface.normal = strandCylinderField T (fun (a : Strand k) _ => a.point) ∪
        straightField T k i := by
  obtain ⟨hr2, hCb, hCc, hCf, hCn⟩ := id hC
  obtain ⟨P, hPc, hPb, hPf, hPn⟩ := H.exists_bornSurface k i hr
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := C.surface.exists_union P
    (by rw [hCc, hPc]; exact disjoint_coreCarrier_bornCarrier hr i hr2.1)
  rw [hPc] at hSc
  rw [hPb, union_empty] at hSb
  rw [hPf] at hSf
  rw [hPn] at hSn
  have hball : ∀ j, (C.ball j).image ⊆ g '' closedBall 0 (r / 2) := by
    rintro j _ ⟨p, hp, rfl⟩
    refine ⟨(r / 2) • p, ?_, by rw [Subsingleton.elim j 0, hCb p hp]⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hr.1])]
    exact mul_le_of_le_one_right (by linarith [hr.1]) (mem_closedBall_zero_iff.1 hp)
  have hmiss : ∀ j, H.bornCarrier k i r ∩ (C.ball j).image = ∅ := fun j =>
    eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxb⟩ => by
      obtain ⟨p, hp, rfl⟩ := hball j hxb
      exact notMem_bornCarrier_half h hr i (mem_closedBall_zero_iff.1 hp) hx
  let G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k :=
    { ball := C.ball
      surface := S
      disjoint' := C.disjoint'
      inter_image' := fun j => by
        rw [hSc, union_inter_distrib_right, hmiss, union_empty, C.inter_image']
      crosses' := fun j => by
        obtain ⟨h1, h2, h3⟩ := C.crosses' j
        refine ⟨?_, fun v hv => ?_, h3.trans (hSn ▸ subset_union_left)⟩
        · have e : H.bornCarrier k i r ∩ range (C.ball j).sphereMap = ∅ :=
            subset_empty_iff.1 ((inter_subset_inter_right _ (range_subset_iff.2 fun p =>
              mem_image_of_mem (C.ball j).toFun (sphere_subset_closedBall p.2))).trans
              (hmiss j).subset)
          rw [hSc, union_inter_distrib_right, e, union_empty, h1]
        · obtain ⟨a, ha, ha'⟩ := h2 v hv
          exact ⟨a, ha, hSf ▸ Or.inl ha'⟩
      inter_boundary' := by
        rw [hSc, union_inter_distrib_right, bornCarrier_inter_boundary hr, union_empty,
          C.inter_boundary']
      crosses_boundary' := fun v hv => hv.elim
      framing_boundary' := empty_subset _
      boundary_eq' := hSb.trans C.boundary_eq' }
  -- outside the ball of radius `r`
  set B : Set W := (fun x => g (r • x)) '' Metric.ball 0 1
  have hold : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r / 2 → H a.1 (w, a.point) ∉ B → ‖w‖ ≤ 2 - r :=
    fun a w hw hx => not_lt.1 fun h' =>
      hx (H.mem_image_ball a.1 hr.1 hr.2 h' (by linarith [hr.1]) a.norm_point_lt)
  have hborn : ∀ q ∈ bornSet r, H i (bornPoint k i q) ∉ B → ‖q.1‖ ≤ 2 - r := fun q hq hx =>
    not_lt.1 fun h' => hx (H.mem_image_ball i hr.1 hr.2 h'
      (mem_ball_zero_iff.1 (bornPoint_mem (k := k) (i := i) hr hq).1)
      (norm_bornArc_lt_one k i hq.2))
  have hle : 2 - r ≤ 2 - r / 2 := by linarith [hr.1]
  have hend : ∀ {s : ℝ}, s = 0 ∨ s = 1 →
      ∃ a : Strand (addPair k i), a.1 = i ∧ bornArc k i s = a.point ∧
        a.direction = Real.cos (Real.pi * s) := by
    rintro s (rfl | rfl)
    · exact ⟨Strand.newPos k i, rfl, (bornArc_ends k i).1,
        (Strand.direction_new k i).1.trans (by simp)⟩
    · exact ⟨Strand.newNeg k i, rfl, (bornArc_ends k i).2,
        (Strand.direction_new k i).2.trans (by simp)⟩
  have hsplit : ∀ a : Strand (addPair k i),
      (∃ b : Strand k, b.1 = a.1 ∧ b.point = a.point ∧ b.direction = a.direction) ∨
        ∃ s : ℝ, (s = 0 ∨ s = 1) ∧ a.1 = i ∧ bornArc k i s = a.point ∧
          a.direction = Real.cos (Real.pi * s) := fun a => by
    rcases Strand.old_or_new k i a with ⟨b, rfl⟩ | rfl | rfl
    · obtain ⟨e1, e2, e3⟩ := Strand.old_spec k i b
      exact Or.inl ⟨b, e1.symm, e2.symm, e3.symm⟩
    · exact Or.inr ⟨0, Or.inl rfl, rfl, (bornArc_ends k i).1,
        (Strand.direction_new k i).1.trans (by simp)⟩
    · exact Or.inr ⟨1, Or.inr rfl, rfl, (bornArc_ends k i).2,
        (Strand.direction_new k i).2.trans (by simp)⟩
  obtain ⟨D, hD⟩ := H.exists_isStandard_of_outside h hr (k := addPair k i) G
    (fun j => by
      refine (hball j).trans ?_
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨r⁻¹ • p, ?_, by simp only [smul_smul, mul_inv_cancel₀ hr.1.ne', one_smul]⟩
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.1.le,
        inv_mul_lt_iff₀ hr.1]
      linarith [mem_closedBall_zero_iff.1 hp, hr.1])
    (fun x hx => by
      show x ∈ S.carrier ↔ _
      rw [hSc, hCc]
      constructor
      · rintro (⟨a, w, hw, rfl⟩ | ⟨q, hq, rfl⟩)
        · obtain ⟨e1, e2, -⟩ := Strand.old_spec k i a
          exact ⟨Strand.old i a, w, hold a w hw hx, by rw [e1, e2]⟩
        · have hw := hborn q hq hx
          obtain ⟨a, ha, ea, -⟩ := hend (eq_zero_or_one_of_outer hr hq hw)
          exact ⟨a, q.1, hw, by
            show H i (q.1, bornArc k i q.2) = _
            rw [ea, ha]⟩
      · rintro ⟨a, w, hw, rfl⟩
        rcases hsplit a with ⟨b, e1, e2, -⟩ | ⟨s, hs, e1, e2, -⟩
        · exact Or.inl ⟨b, w, hw.trans hle, by rw [e1, e2]⟩
        · exact Or.inr ⟨(w, s), mem_bornSet_outer hr hw hs, by
            show H i (w, bornArc k i s) = _
            rw [e2, e1]⟩)
    (fun p hp => by
      show p ∈ S.frames ↔ _
      rw [hSf, hCf]
      constructor
      · rintro (⟨a, w, u, v, hw, hneg, rfl⟩ | ⟨q, hq, u, v, hu, hv, hdet, rfl⟩)
        · obtain ⟨e1, e2, e3⟩ := Strand.old_spec k i a
          exact ⟨Strand.old i a, w, u, v, hold a w hw hp, by rwa [e3], by rw [e1, e2]⟩
        · have hw := hborn q hq hp
          have hs := eq_zero_or_one_of_outer hr hq hw
          obtain ⟨hu2, hv2, hneg⟩ := (outer_iff hr hw hs u v).1 ⟨hu, hv, hdet⟩
          obtain ⟨a, ha, ea, hdir⟩ := hend hs
          exact ⟨a, q.1, u.1, v.1, hw, by rwa [hdir],
            by simp only [bornPoint, bornVector, hu2, hv2, zero_smul, ea, ha]⟩
      · rintro ⟨a, w, u, v, hw, hneg, rfl⟩
        rcases hsplit a with ⟨b, e1, e2, e3⟩ | ⟨s, hs, e1, e2, e3⟩
        · exact Or.inl ⟨b, w, u, v, hw.trans hle, by rwa [e3], by rw [e1, e2]⟩
        · obtain ⟨hu, hv, hdet⟩ := (outer_iff hr (q := (w, s)) hw hs (u, 0) (v, 0)).2
            ⟨rfl, rfl, by rwa [← e3]⟩
          exact Or.inr ⟨(w, s), mem_bornSet_outer hr hw hs, (u, 0), (v, 0), hu, hv, hdet,
            by simp only [bornPoint, bornVector, zero_smul, e2, e1]⟩)
    fun v hv => by
      show v ∈ S.normal ↔ _
      rw [hSn, hCn]
      constructor
      · rintro (⟨a, w, hw, rfl⟩ | ⟨q, hq, rfl⟩)
        · obtain ⟨e1, e2, -⟩ := Strand.old_spec k i a
          exact ⟨Strand.old i a, w, hold a w hw hv, by rw [e1, e2]⟩
        · have hw := hborn q hq hv
          obtain ⟨a, ha, ea, -⟩ := hend (eq_zero_or_one_of_outer hr hq hw)
          exact ⟨a, q.1, hw, by
            show H.push i (q.1, bornArc k i q.2) _ = _
            rw [ea, ha]⟩
      · rintro ⟨a, w, hw, rfl⟩
        rcases hsplit a with ⟨b, e1, e2, -⟩ | ⟨s, hs, e1, e2, -⟩
        · exact Or.inl ⟨b, w, hw.trans hle, by rw [e1, e2]⟩
        · exact Or.inr ⟨(w, s), mem_bornSet_outer hr hw hs, by
            show H.push i (w, bornArc k i s) _ = _
            rw [e2, e1]⟩
  exact ⟨G, D, hD, rfl, hSc, hSf, hSn, hSb, fun p hp => bornFilling_ball H h hr i hC hD rfl hp,
    bornFilling_carrier H h hr i hC hD hSc, bornFilling_normal H h hr i hC hD hSn⟩

end Lasagna.HandleChart

end
