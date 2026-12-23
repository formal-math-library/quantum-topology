import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Planar.Chart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.StandardMeridians
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Transport

/-!
# Plane drawings of cut surfaces

The circles round the holes of the standard surface are carried onto the circles of any pointed
system, the lowest middle point onto the marked point, so the plane chart of the standard surface
draws the complement of the circles and the point.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsPointedSystem.exists_planeDrawing`: the
  drawing. -/

open Set Function Topology

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

namespace Planar

open _root_.FloerTheory.AbsoluteGrading.Planar

open _root_.Canon FurtherProofs.DInvariant.Canon Canon.HandlebodyProfile Canon.RegularFunction

variable {g : ℕ}

/-- The lowest point over the middle. -/
theorem exists_lowestMiddle (g : ℕ) :
    ∃ x : HandlebodyProfile.Surface g, ∀ y, y = x ↔
      planeCoord (incl y) = 0 ∧ incl y 2 ≤ 0 := by
  set m : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -√edge] with hm
  have hprof : ∀ p : EuclideanSpace ℝ (Fin 3), planeCoord p = 0 → profile g p = edge := fun p hp => by
    refine profile_eq_edge ?_
    rintro (_ | i)
    · rw [factor_none, hp, map_zero, sub_zero]
      nlinarith [two_le_outerRadius g]
    · rw [factor_some, hp, zero_sub, Complex.normSq_neg, Complex.normSq_eq_norm_sq]
      nlinarith [(norm_holeCentre i).2.1]
  have hq0 : planeCoord m = 0 := by simp [hm, planeCoord_apply, Complex.ext_iff]
  have hr : HandlebodyProfile.rounded g m = 0 := by
    rw [HandlebodyProfile.rounded, hprof m hq0]
    simp [hm, Real.sq_sqrt edge_pos.le]
  refine ⟨⟨m, hr⟩, fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro rfl
    exact ⟨hq0, by simp [incl, hm]⟩
  · refine isEmbedding_incl.injective ?_
    show incl y = m
    have h := hprof _ hy.1
    have h0 : HandlebodyProfile.rounded g (incl y) = 0 := toFun_incl y
    rw [HandlebodyProfile.rounded, h] at h0
    have hq := hy.1
    rw [planeCoord_apply, Complex.ext_iff] at hq
    ext k
    fin_cases k
    · simpa [hm] using hq.1
    · simpa [hm] using hq.2
    · show incl y 2 = _
      have hsq : √(incl y 2 ^ 2) = -incl y 2 := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hy.2]
      rw [show incl y 2 ^ 2 = edge by linarith] at hsq
      simp [hm, hsq]

/-- The circles round the holes form a maximal cut system and with the lowest middle point are all
that the chart leaves out. -/
theorem exists_holeVertex (g : ℕ) [ConnectedSpace (HandlebodyProfile.Surface g)] :
    ∃ v : CutVertex g (HandlebodyProfile.Surface g), ∃ x ∉ ⋃ i, (v.curve i).range,
      ∀ y ∉ ⋃ i, (v.curve i).range, y ≠ x → y ∈ chartDomain g := by
  choose a _ ha using fun i : Fin g => StandardSurface.exists_holeCircle i.isLt
  obtain ⟨w, hw, -⟩ := StandardSurface.exists_arcVertex g
  obtain ⟨x, hx⟩ := exists_lowestMiddle g
  have hgap : ∀ i j : Fin g, i ≠ j → 3 ≤ |(3 : ℝ) * ((i : ℕ) + 1) - 3 * ((j : ℕ) + 1)| := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  have hb : ∀ (i : Fin g) t, incl (w.curve i t) 0 = 3 * (((i : ℕ) : ℝ) + 1) ∧
      1 ≤ incl (w.curve i t) 1 := by
    intro i t
    rw [hw]
    obtain ⟨hy, -, -, -⟩ := StandardSurface.arcPlane_mem i.isLt (t, 0)
    refine ⟨(StandardSurface.arcBand_coord i.isLt true (t, 0)).1.trans
      (by simp [StandardSurface.arcAbscissa, StandardSurface.holeAbscissa]), ?_⟩
    simpa [StandardSurface.arcCurve, StandardSurface.incl_arcBand i.isLt,
      StandardSurface.arcPoint, StandardSurface.sign, StandardSurface.holeEdge,
      StandardSurface.arcAbscissa, StandardSurface.holeAbscissa] using hy.1
  have ht : ∀ i : Fin g, incl (w.curve i (1 / 2)) = !₂[3 * (((i : ℕ) : ℝ) + 1), 1, 0] := fun i => by
    rw [hw]
    show incl (StandardSurface.arcBand g i true (1 / 2, 0)) = _
    simp [StandardSurface.incl_arcBand i.isLt, StandardSurface.arcPoint, StandardSurface.arcPlane,
      StandardSurface.arcMiddle, StandardSurface.arcRadius, StandardSurface.sign,
      StandardSurface.holeEdge, StandardSurface.arcAbscissa, StandardSurface.holeAbscissa,
      show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
    ring
  have hcut : IsCutSystem a := by
    refine isCutSystem_of_meetsOnce (StandardCollar.orientation g) (y := w.curve)
      (fun i j hij => disjoint_left.2 ?_)
      (fun i => StandardSurface.isTransverse_and_ncard_of_circles (ha i) (hb i) (ht i))
      (fun i j hij => disjoint_left.2 ?_)
    all_goals
      rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      have h0 := congrArg (fun p => incl p 0) e
      simp only [(hb _ _).1, ha] at h0
      simp at h0
      have := hgap i j hij
      have h1 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
      have h2 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * t))
      rw [le_abs] at this
      rcases this with this | this <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have : ConnectedSpace (StandardCollar.surface g).carrier :=
    ‹ConnectedSpace (HandlebodyProfile.Surface g)›
  refine ⟨⟨a, hcut, hcut.not_isPreconnected_compl_sdiff (S := StandardCollar.surface g)
    (StandardSurface.hasEulerChar_surface g)⟩, x, ?_, fun y hy hyx => ⟨fun h => hyx ((hx y).2 h), ?_⟩⟩
  · rw [mem_iUnion]
    rintro ⟨i, t, e⟩
    have h := ((hx x).1 rfl).1
    rw [← e, ha, planeCoord_apply, Complex.ext_iff] at h
    simp at h
    have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith [h.1, Real.neg_one_le_cos (2 * Real.pi * t)]
  rintro ⟨h2, hf⟩
  have hr : HandlebodyProfile.rounded g (incl y) = 0 := toFun_incl y
  obtain ⟨k, hk⟩ : ∃ k, factor g k (incl y) < 1 / 2 := by
    by_contra hne
    push Not at hne
    rw [HandlebodyProfile.rounded, profile_eq_edge hne, h2] at hr
    simp [edge_pos.ne'] at hr
  have h0 : factor g k (incl y) = 0 := by
    have hs := sq_height hr hk
    rw [h2] at hs
    have hb1 : bump (1 - 2 * factor g k (incl y)) = bump 1 := by
      simp only [edge] at hs
      linarith
    linarith [strictMonoOn_bump.injOn (mem_Ici.2 (by linarith)) (mem_Ici.2 zero_le_one) hb1]
  rcases k with _ | i
  · rw [h0] at hf
    norm_num at hf
  set q : ℂ := planeCoord (incl y) - holeCentre i
  have hq : ‖q‖ = 1 := by
    have := factor_some i (incl y)
    rw [h0] at this
    have hn : Complex.normSq q = 1 := by linarith
    rw [Complex.norm_def, hn, Real.sqrt_one]
  refine hy (mem_iUnion.2 ⟨i, Complex.arg q / (2 * π), isEmbedding_incl.injective ?_⟩)
  have hc := Complex.norm_mul_cos_add_sin_mul_I q
  rw [hq, Complex.ofReal_one, one_mul, Complex.ext_iff] at hc
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add, q, Complex.sub_re,
    Complex.sub_im, planeCoord_apply, holeCentre] at hc
  refine (ha i _).trans ?_
  rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
  ext n
  fin_cases n
  · simp [q, planeCoord_apply, holeCentre] at hc ⊢
    linarith [hc.1]
  · simp [q, planeCoord_apply, holeCentre] at hc ⊢
    linarith [hc.2]
  · simp [h2]

end Planar

/-- **The drawing**: the complement of the circles and the marked point of a pointed system is
diffeomorphic to an open set of the plane. -/
theorem IsPointedSystem.exists_planeDrawing {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {z : S} {g : ℕ} {a : Fin g → Circle → S} (ha : IsPointedSystem z a) :
    ∃ Φ : OpenPartialHomeomorph S ℂ, Φ.source = (insert z (⋃ i, range (a i)))ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.symm Φ.target := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have := ha.isOfType.compactSpace
  obtain ⟨T, -, -, d, -, -, -, _, hT⟩ := exists_planeModel S ha.isOfType
  have hs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (d ∘ a i) := fun i => by
    obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1
      (ha.isSmoothEmbedding i)
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨d.contMDiff.comp h₁, d.injective.comp h₂, fun x => ?_⟩
    rw [mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) _)
      (h₁.mdifferentiable (by simp) _), ← d.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (d.mfderivToContinuousLinearEquiv (by simp) (a i x)).injective.comp (h₃ x)
  have himg : (⋃ i, range (d ∘ a i)) = d '' ⋃ i, range (a i) := by
    rw [image_iUnion]
    simp only [range_comp]
  obtain ⟨v₁, hv₁⟩ := DInvariant.exists_cutVertex_of_circles hT (Diffeomorph.refl (𝓡 2) T.carrier ∞)
    hs (fun i j hij => by
      simp only [range_comp d]
      exact disjoint_image_of_injective d.injective (ha.disjoint hij))
    (by
      rw [himg, ← image_compl_eq (show Bijective d from d.bijective)]
      exact ha.isConnected_compl.image _ d.continuous.continuousOn)
  have : ConnectedSpace (Canon.HandlebodyProfile.Surface g) :=
    (Canon.StandardSurface.isSurfaceOfType g).connectedSpace
  have : ConnectedSpace (Canon.StandardCollar.surface g).carrier :=
    ‹ConnectedSpace (Canon.HandlebodyProfile.Surface g)›
  obtain ⟨v₀, x, hx, hdom⟩ := Planar.exists_holeVertex g
  obtain ⟨ε, -, hε⟩ := Canon.CutVertex.exists_diffeomorph_image_eq
    (S' := Canon.StandardCollar.surface g) v₁ v₀
  change ∀ i, ε '' (v₁.curve i).range = ((v₀.curve i).range : Set (Canon.StandardCollar.surface g).carrier) at hε
  set H : Set (Canon.StandardCollar.surface g).carrier := ⋃ i, (v₀.curve i).range with hHdef
  have hH : ε '' (d '' ⋃ i, range (a i)) = H := by
    rw [← himg, image_iUnion, hHdef]
    exact iUnion_congr fun i =>
      (congrArg (ε '' ·) ((image_id _).symm.trans (hv₁ i).symm)).trans (hε i)
  have hz : ε (d z) ∉ H := fun h => by
    rw [← hH] at h
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h
    rw [d.injective (ε.injective e)] at hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ha.notMem i hi
  obtain ⟨m, hm, hmfix, -, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 2) (isClosed_iUnion_of_finite fun i => (v₀.curve i).isCompact_range.isClosed
      : IsClosed H).isOpen_compl v₀.isCutSystem.2.isPreconnected
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hz hx
  set ψ := (d.trans ε).trans m
  set U : Set S := (insert z (⋃ i, range (a i)))ᶜ
  have hU : IsOpen U := by
    rw [show U = (insert z (⋃ i, range (a i)))ᶜ from rfl, insert_eq]
    exact (isClosed_singleton.union ha.isClosed_iUnion).isOpen_compl
  have hmem : ∀ y ∈ U, ψ y ∈ Planar.chartDomain g := fun y hy => by
    refine hdom _ (fun h => ?_) fun e => hy (Or.inl (ψ.injective (e.trans hm.symm)))
    have h' : m (ε (d y)) ∈ H := h
    rw [← hH] at h'
    obtain ⟨_, ⟨p, hp, rfl⟩, e⟩ := h'
    have hmp : m (ε (d p)) = ε (d p) := hmfix _ fun h => h (hH.le ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    exact hy (Or.inr ((ψ.injective (show ψ p = ψ y from hmp.trans e)) ▸ hp))
  have hsm : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Planar.planeChart g ∘ ψ) y := fun y hy =>
    (Planar.contMDiffAt_planeChart (hmem y hy)).comp y ψ.contMDiff.contMDiffAt
  have hloc : ∀ y ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Planar.planeChart g ∘ ψ) y := by
    intro y hy
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.eventually_of_mem (hU.mem_nhds hy) hsm) ?_
    have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Planar.planeChart g ∘ ψ) y) := by
      rw [mfderiv_comp y ((Planar.contMDiffAt_planeChart (hmem y hy)).mdifferentiableAt (by simp))
        (ψ.contMDiff.mdifferentiable (by simp) y)]
      exact (Planar.injective_mfderiv_planeChart (hmem y hy)).comp
        (ψ.mfderivToContinuousLinearEquiv (by simp) y).injective
    have key : ∀ L : ℂ →L[ℝ] ℂ, Injective L → Bijective L := fun L hL =>
      ⟨hL, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hL⟩
    exact key _ hinj
  have : Nonempty S := ⟨z⟩
  obtain ⟨Φ, hsrc, -, -, h1, h2⟩ := Manifold.exists_openPartialHomeomorph_of_injOn hU
    (fun p hp q hq e => ψ.injective
      (Planar.injOn_planeChart g (hmem p hp) (hmem q hq) e)) hloc
  exact ⟨Φ, hsrc, h1, h2⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
