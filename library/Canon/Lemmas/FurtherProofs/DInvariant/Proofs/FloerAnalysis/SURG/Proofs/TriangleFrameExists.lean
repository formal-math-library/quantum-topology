import Canon.Lemmas.FloerAnalysis.SURG.TriangleDiscs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleCoordinates

/-!
# The frame of the surgery triangle from its parts

Coordinates on the surface of a tube with tunnels and disjoint lower circles that do not separate,
cross the cores and the two axes transversally and miss finitely many special points form a frame
for the surgery triangle.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.IsTriangleCoordinates.exists_frame`.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate

open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

open HeegaardFloer (velocity)

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- The direction of the meridian of the knot in the coordinates of the torus, with period `2 π`.
The frame of the surgery triangle calls this axis `v = 0` its longitude. -/
@[reducible] def meridianDirection : ℝ × ℝ :=
  ((2 * π)⁻¹, 0)

/-- The direction of the longitude of the knot in the coordinates of the torus, with period `2 π`.
The frame of the surgery triangle calls this axis `u = 0` its meridian. -/
@[reducible] def longitudeDirection : ℝ × ℝ :=
  (0, (2 * π)⁻¹)

/-- The twelve points of a core at which the thin graphs can meet it or one another. -/
def phasePoints {S : Type*} {t : ℕ} (G : Fin t → ℝ × ℝ → S) : Set S :=
  range fun x : Fin t × Fin 12 => G x.1 ((x.2 : ℕ) * (π / 6), 0)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {φ : Fin t → E3 → Y} {T : Knot.Tube K} {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oY : Manifold.Orientation (𝓡 3) Y} {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {a₀ θ₀ R : ℝ} {G : Fin t → ℝ × ℝ → S} {A : ℝ × ℝ → S}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Along the meridian direction the angle about the knot grows and the point of the knot stays. -/
theorem torusPlane_smul_meridianDirection (T : Knot.Tube K) (a₀ θ₀ s : ℝ) :
    torusPlane T a₀ θ₀ (s • meridianDirection) = T 0 (a₀, (Circle.exp (θ₀ + s) : ℂ)) := by
  simp only [torusPlane, torusCoord, Prod.smul_mk, smul_eq_mul, mul_zero, sub_zero]
  rw [show 2 * π * (s * (2 * π)⁻¹) = s by field_simp]

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Along the longitude direction the point of the knot moves, against the direction of the knot,
and the angle about the knot stays. -/
theorem torusPlane_smul_longitudeDirection (T : Knot.Tube K) (a₀ θ₀ s : ℝ) :
    torusPlane T a₀ θ₀ (s • longitudeDirection) = T 0 (a₀ - s, (Circle.exp θ₀ : ℂ)) := by
  simp only [torusPlane, torusCoord, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero]
  rw [show 2 * π * (s * (2 * π)⁻¹) = s by field_simp]

namespace IsTriangleCoordinates

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [RiemannSurface S] in
/-- Lines along the axes are in the cross. -/
theorem axis_mem_cross (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A) (s : ℝ) :
    (0 : ℝ × ℝ) + s • meridianDirection ∈ cross R ∧
      (0 : ℝ × ℝ) + s • longitudeDirection ∈ cross R :=
  ⟨mem_cross.2 (Or.inr ⟨0, by simpa using H.pos⟩), mem_cross.2 (Or.inl ⟨0, by simpa using H.pos⟩)⟩

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- An axis of the torus is an embedded circle. -/
theorem isSmoothEmbedding_axis (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)
    {w : ℝ × ℝ} (hw : w = meridianDirection ∨ w = longitudeDirection) :
    (∀ s : ℝ, Manifold.circleDescent (fun u => A (0 + u • w)) (Circle.exp s) = A (0 + s • w)) ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
        (Manifold.circleDescent fun u => A (0 + u • w)) := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hw0 : w ≠ 0 := by
    rcases hw with rfl | rfl <;> simp [Prod.ext_iff, Real.pi_ne_zero]
  have hmem : ∀ s : ℝ, (0 : ℝ × ℝ) + s • w ∈ cross R := fun s => by
    rcases hw with rfl | rfl
    exacts [(H.axis_mem_cross s).1, (H.axis_mem_cross s).2]
  have hper : Periodic (fun u => A (0 + u • w)) (2 * π) := fun u => by
    rcases hw with rfl | rfl
    · refine Eq.trans (congrArg A ?_) (H.periodic (0 + u • meridianDirection) 1 0)
      ext <;> simp [add_mul]
      field_simp
    · refine Eq.trans (congrArg A ?_) (H.periodic (0 + u • longitudeDirection) 0 1)
      ext <;> simp [add_mul]
      field_simp
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun u => A (0 + u • w) := fun u =>
    (H.isLocalDiffeomorphAt _ (hmem u)).contMDiffAt.comp u
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff u)
  refine ⟨fun s => Manifold.circleDescent_exp hper s,
    Manifold.isSmoothEmbedding_circleDescent (by simp) hs hper (fun s h0 => ?_) fun a b e => ?_⟩
  · have hd := (H.isLocalDiffeomorphAt _ (hmem s)).bijective_mfderiv (by simp)
    refine hw0 (hd.1 (Eq.trans ?_ (map_zero _).symm))
    rw [← curveVelocity_line
      ((H.isLocalDiffeomorphAt _ (hmem s)).mdifferentiableAt (by simp))]
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u => A (0 + u • w)) s (1 : ℝ) = 0
    rw [h0]
    rfl
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := H.injective _ (hmem a) _ (hmem b) e
    rcases hw with rfl | rfl
    · refine ⟨m, ?_⟩
      simp [← sub_mul] at hm
      rw [← hm]
      field_simp
    · refine ⟨n, ?_⟩
      simp [← sub_mul] at hn
      rw [← hn]
      field_simp

/-- **A frame from coordinates and lower circles.** -/
theorem exists_frame (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    {α : Fin (t + 1) → Circle → S}
    (hα : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α k))
    (hαd : Pairwise fun k k' => Disjoint (range (α k)) (range (α k')))
    (hαc : IsPreconnected (⋃ k, range (α k))ᶜ)
    (hcore : ∀ k i u v, α k u = graphCircle (G i) 0 v →
      (conj (velocity (α k) u) * velocity (graphCircle (G i) 0) v).im ≠ 0)
    (haxis : ∀ w, w = meridianDirection ∨ w = longitudeDirection → ∀ k u v,
      α k u = Manifold.circleDescent (fun s => A (0 + s • w)) v →
        (conj (velocity (α k) u) *
          velocity (Manifold.circleDescent fun s => A (0 + s • w)) v).im ≠ 0)
    (hphase : ∀ k, Disjoint (range (α k)) (phasePoints G))
    (hbase : ∀ k, A (3 * R / 4, 3 * R / 4) ∉ range (α k)) (hzero : ∀ k, A (0, 0) ∉ range (α k)) :
    ∃ F : TriangleFrame S t, F.lower = α ∧ F.band = G ∧ F.torus = A ∧
      F.base = A (3 * R / 4, 3 * R / 4) ∧ F.radius ≤ R := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hR := H.pos
  have hR2 := H.lt_half
  have hαs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => α k (Circle.exp θ) := fun k =>
    ((hα k).contMDiff.comp contMDiff_circleExp).of_le (by simp)
  have hclosed : IsClosed (⋃ k, range (α k)) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (hα k).isEmbedding.continuous).isClosed
  -- a square about the crossing without lower circles
  obtain ⟨r₀, hr₀, hsq⟩ : ∃ r₀ > 0, ∀ x : ℝ × ℝ, dist x 0 < r₀ → A x ∉ ⋃ k, range (α k) := by
    refine Metric.eventually_nhds_iff.1 (((H.isLocalDiffeomorphAt 0
      (mem_cross.2 (Or.inl ⟨0, by simpa using hR⟩))).contMDiffAt.continuousAt.tendsto).eventually
        (hclosed.isOpen_compl.mem_nhds fun hm => ?_))
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact hzero k hk
  set r : ℝ := min R (r₀ / 2) with hr
  have hr0 : 0 < r := lt_min hR (by linarith)
  have hrR : r ≤ R := min_le_left _ _
  have hsub : cross r ⊆ cross R := fun x hx => mem_cross.2 ((mem_cross.1 hx).imp
    (fun ⟨m, hm⟩ => ⟨m, hm.trans_le hrR⟩) fun ⟨m, hm⟩ => ⟨m, hm.trans_le hrR⟩)
  have hb : (3 * R / 4, 3 * R / 4) ∈ cross R :=
    mem_cross.2 (Or.inl ⟨0, by rw [Int.cast_zero, sub_zero, abs_of_pos (by linarith)]; linarith⟩)
  refine ⟨{ lower := α, band := G, torus := A, radius := r, base := A (3 * R / 4, 3 * R / 4)
            radius_pos := hr0, radius_lt := by linarith
            lower_isSmoothEmbedding := hα, lower_disjoint := hαd
            isBand := H.isBand, band_pos := H.band_pos, band_disjoint := H.band_disjoint
            torus_periodic := H.periodic
            torus_isLocalDiffeomorphAt := fun x hx => H.isLocalDiffeomorphAt x (hsub hx)
            torus_injective := fun x hx y hy => H.injective x (hsub hx) y (hsub hy)
            torus_pos := fun x hx => H.torus_pos x (hsub hx)
            band_ne_torus := fun i p hp x hx => H.band_ne i p hp x (hsub hx)
            lower_transverse_core := ?_, lower_transverse_meridian := ?_
            lower_transverse_longitude := ?_, lower_avoids := ?_, lower_avoids_phases := ?_
            lower_isPreconnected := hαc, base_notMem := ?_, base_outside := ?_
            outside_isPreconnected :=
              H.isPreconnected_outside h hφ (by linarith) (by linarith) },
    rfl, rfl, rfl, rfl, hrR⟩
  · intro k θ i s e
    have hs : ((0 : ℝ × ℝ) + s • ((1 : ℝ), (0 : ℝ))) = (s, 0) := by simp
    have hg := (H.isBand i).isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
      (fun _ => by simp)
    have hl := signedArea_ne_zero_of_line (hαs k)
      ((hg.contMDiff.comp contMDiff_circleExp).of_le (by simp)) (hcore k i)
      (G := G i) (x := 0) (w := ((1 : ℝ), (0 : ℝ))) (θ := θ) (s := s)
      (fun u => (Manifold.circleDescent_exp
        ((H.isBand i).periodic_graph (h := 0) fun _ => rfl) u).trans (by simp))
      ((H.isBand i).contMDiff.mdifferentiable (by simp) _) (by rw [hs]; exact e)
    rwa [hs] at hl
  · intro k θ v e
    obtain ⟨heq, hemb⟩ := H.isSmoothEmbedding_axis (w := longitudeDirection) (Or.inr rfl)
    have hs : ((0 : ℝ × ℝ) + (2 * π * v) • longitudeDirection) = (0, v) := by
      ext <;> simp [mul_comm, mul_assoc]
      field_simp
    have hl := signedArea_ne_zero_of_line (hαs k)
      ((hemb.contMDiff.comp contMDiff_circleExp).of_le (by simp))
      (haxis _ (Or.inr rfl) k) (θ := θ) (s := 2 * π * v) heq
      ((H.isLocalDiffeomorphAt _ (H.axis_mem_cross _).2).mdifferentiableAt (by simp))
      (by rw [hs]; exact e)
    rw [hs] at hl
    intro h0
    set D : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A (0, v)
    set V := curveVelocity (fun φ => α k (Circle.exp φ)) θ
    refine hl (show signedArea V (D longitudeDirection) = 0 from ?_)
    have h0' : signedArea V (D ((0 : ℝ), (1 : ℝ))) = 0 := h0
    rw [show longitudeDirection = (2 * π)⁻¹ • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
    simp only [signedArea, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im] at h0' ⊢
    linear_combination (2 * π)⁻¹ * h0'
  · intro k θ u e
    obtain ⟨heq, hemb⟩ := H.isSmoothEmbedding_axis (w := meridianDirection) (Or.inl rfl)
    have hs : ((0 : ℝ × ℝ) + (2 * π * u) • meridianDirection) = (u, 0) := by
      ext <;> simp [mul_comm, mul_assoc]
      field_simp
    have hl := signedArea_ne_zero_of_line (hαs k)
      ((hemb.contMDiff.comp contMDiff_circleExp).of_le (by simp))
      (haxis _ (Or.inl rfl) k) (θ := θ) (s := 2 * π * u) heq
      ((H.isLocalDiffeomorphAt _ (H.axis_mem_cross _).1).mdifferentiableAt (by simp))
      (by rw [hs]; exact e)
    rw [hs] at hl
    intro h0
    set D : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A (u, 0)
    set V := curveVelocity (fun φ => α k (Circle.exp φ)) θ
    refine hl (show signedArea V (D meridianDirection) = 0 from ?_)
    have h0' : signedArea V (D ((1 : ℝ), (0 : ℝ))) = 0 := h0
    rw [show meridianDirection = (2 * π)⁻¹ • ((1 : ℝ), (0 : ℝ)) by simp, map_smul]
    simp only [signedArea, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im] at h0' ⊢
    linear_combination (2 * π)⁻¹ * h0'
  · intro x h1 h2
    refine hsq x ?_
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (max_le h1 h2).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  · intro i s hs hmem
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    obtain ⟨j, hj⟩ : ∃ j : ℤ, s = j * (π / 6) := by
      rcases hs with hs | hs | hs
      · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
        exact ⟨6 * n, by rw [← hn]; push_cast; ring⟩
      · obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 hs
        exact ⟨3 * (2 * n + 1), by rw [hn]; push_cast; ring⟩
      · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
        exact ⟨6 * n + 2, by rw [show s = n * π + π / 3 by linarith]; push_cast; ring⟩
    refine disjoint_left.1 (hphase k) hk
      ⟨(i, ⟨(j % 12).toNat, by omega⟩), ?_⟩
    have hj' : s = ((j % 12).toNat : ℝ) * (π / 6) + ((j / 12 : ℤ) : ℝ) * (2 * π) := by
      have h1 : ((j % 12).toNat : ℤ) = j - 12 * (j / 12) := by omega
      have h2 : ((j % 12).toNat : ℝ) = j - 12 * ((j / 12 : ℤ) : ℝ) := by exact_mod_cast h1
      rw [h2, hj]
      ring
    rw [hj', (H.isBand i).periodic_int]
  · intro hmem
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    exact hbase k hk
  · rintro (hm | ⟨x, hx, e⟩)
    · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
      exact H.band_ne i p ((show |p.2| < 1 / 2 from hp).trans (by norm_num)) _ hb e
    · have hxR : x ∈ cross R := mem_cross.2 ((mem_cross.1 hx).imp
        (fun ⟨m, hm⟩ => ⟨m, hm.trans_le (by linarith)⟩)
        fun ⟨m, hm⟩ => ⟨m, hm.trans_le (by linarith)⟩)
      obtain ⟨⟨m, hm⟩, n, hn⟩ := H.injective x hxR _ hb e
      have far : ∀ k : ℤ, ¬|3 * R / 4 + k| < r / 2 := fun k hk => by
        obtain ⟨k1, k2⟩ := abs_lt.1 hk
        have a : (-1 : ℝ) < k := by linarith
        have b : (k : ℝ) < 0 := by linarith
        have a' : -1 < k := by exact_mod_cast a
        have b' : k < 0 := by exact_mod_cast b
        omega
      rcases mem_cross.1 hx with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine far (m - k) ?_
        rwa [Int.cast_sub, show 3 * R / 4 + ((m : ℝ) - k) = x.1 - k by simp at hm; linarith]
      · refine far (n - k) ?_
        rwa [Int.cast_sub, show 3 * R / 4 + ((n : ℝ) - k) = x.2 - k by simp at hn; linarith]

end IsTriangleCoordinates

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
