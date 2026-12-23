/-
Bands about circles of oriented surfaces.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.ThinAnnulus
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.ArcChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Bands about circles

An embedded circle of an oriented surface, with no smoothness, is the core of a band.

Route: one part of the circle is an interval of an embedded plane and the rest an interval of a
second plane that agrees with the first near both ends, up to a reflection.  The orientation of the
surface excludes the reflection, so two thin strips about the intervals make a band.

## Main results

* `InstantonKnot.exists_plane_of_arc`: a plane whose real line follows an arc.
* `InstantonKnot.exists_band_of_circle`: the band.
-/

open Set Metric Topology Filter Function
open scoped Manifold ComplexConjugate

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [TopologicalSpace X]

/-- An arc of a surface is part of the real line of an embedded plane, with its parameter. -/
theorem exists_plane_of_arc [T2Space X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {c : ℝ → X} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn c (Icc a b)) (hi : InjOn c (Icc a b)) :
    ∃ f : ℂ → X, IsOpenEmbedding f ∧ ∀ t ∈ Icc a b, f t = c t := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hmap : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc a b := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨f, hf, -, hf0, hf1, himg⟩ := Surface.exists_segmentChart hX
    (γ := fun s => c (a + (b - a) * s)) (hc.comp (by fun_prop) hmap)
    (fun s hs t ht h => by
      have := hi (hmap s hs) (hmap t ht) h
      exact mul_left_cancel₀ hba.ne' (add_left_cancel this)) isOpen_univ (mapsTo_univ _ _)
  -- the parameter of the arc in the plane
  let P := hf.toOpenPartialHomeomorph f
  set θ : ℝ → ℝ := fun t => (P.symm (c t)).re with hθ
  have hex : ∀ t ∈ Icc a b, ∃ x : ℝ, f x = c t := fun t ht => by
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ : c t ∈ f '' (Complex.ofReal '' Icc 0 1) := by
      rw [himg]
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 ht.1) hba.le,
        (div_le_one hba).2 (sub_le_sub_right ht.2 a)⟩, ?_⟩
      exact congrArg c (by rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel])
    exact ⟨x, hx⟩
  have hfθ : ∀ t ∈ Icc a b, f (θ t) = c t := fun t ht => by
    obtain ⟨x, hx⟩ := hex t ht
    have : P.symm (c t) = x := hx ▸ P.left_inv (by simp [P])
    show f ((P.symm (c t)).re : ℂ) = c t
    rw [this, Complex.ofReal_re, hx]
  have hθc : ContinuousOn θ (Icc a b) := Complex.continuous_re.comp_continuousOn
    (P.continuousOn_symm.comp hc fun t ht => by
      obtain ⟨x, hx⟩ := hex t ht
      simp [P, ← hx])
  have hθ0 : θ a = 0 := by
    have := hf.injective ((hfθ a ⟨le_rfl, hab.le⟩).trans (show c a = f 0 by rw [hf0]; simp))
    exact_mod_cast this
  have hθ1 : θ b = 1 := by
    have := hf.injective ((hfθ b ⟨hab.le, le_rfl⟩).trans (show c b = f 1 by rw [hf1]; simp))
    exact_mod_cast this
  have hθm : StrictMonoOn θ (Icc a b) := hθc.strictMonoOn_of_injOn_Icc hab.le
    (by rw [hθ0, hθ1]; exact zero_le_one) fun s hs t ht h =>
      hi hs ht (by rw [← hfθ s hs, h, hfθ t ht])
  -- it extends to the whole line
  set p : ℝ → ℝ := fun t => projIcc a b hab.le t with hp
  have hpm : ∀ t, p t ∈ Icc a b := fun t => (projIcc a b hab.le t).2
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hχ : StrictMono fun t => θ (p t) + (t - p t) := fun s t hst => by
    have h1 : p s ≤ p t := monotone_projIcc hab.le hst.le
    have h2 : p t - p s ≤ t - s := by
      have := (LipschitzWith.projIcc hab.le).dist_le_mul t s
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_pos (sub_pos.2 hst)] at this
      exact (le_abs_self _).trans this
    rcases h1.eq_or_lt with h | h
    · simp only [h]
      linarith
    · have := hθm (hpm s) (hpm t) h
      show θ (p s) + (s - p s) < θ (p t) + (t - p t)
      linarith
  let g : ℂ → ℂ := fun z => ⟨θ (p z.re) + (z.re - p z.re), z.im⟩
  have hgc : Continuous g := by
    have h1 : Continuous fun t => θ (p t) := hθc.comp_continuous hpc hpm
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((h1.comp Complex.continuous_re).add (Complex.continuous_re.sub
        (hpc.comp Complex.continuous_re))).prodMk Complex.continuous_im)
  have hgi : Injective g := fun z w h => by
    have h := Complex.mk.injEq .. ▸ h
    exact Complex.ext (hχ.injective h.1) h.2
  refine ⟨f ∘ g, hf.comp (.of_continuous_injective_isOpenMap hgc hgi fun U hU =>
    Complex.isOpen_image_of_continuousOn_of_injOn hU hgc.continuousOn hgi.injOn), fun t ht => ?_⟩
  have h1 : p t = t := congrArg Subtype.val (projIcc_of_mem hab.le ht)
  rw [← hfθ t ht, comp_apply]
  congr 1
  exact Complex.ext (by simp [g, h1]) (by simp [g])

/-- The circle as the line modulo the period `p`. -/
private theorem circleExp_eq_iff {p s t : ℝ} (hp : 0 < p) :
    Circle.exp (2 * Real.pi / p * s) = Circle.exp (2 * Real.pi / p * t) ↔
      ∃ m : ℤ, s = t + p * m :=
  Circle.exp_eq_exp.trans <| exists_congr fun m => by
    rw [show 2 * Real.pi / p * t + m * (2 * Real.pi) = 2 * Real.pi / p * (t + p * m) by field_simp,
      mul_right_inj' (div_pos Real.two_pi_pos hp).ne']

private theorem exists_circleExp_eq {p : ℝ} (hp : 0 < p) (a : ℝ) (u : Circle) :
    ∃ t ∈ Ico a (a + p), Circle.exp (2 * Real.pi / p * t) = u := by
  set x := p / (2 * Real.pi) * (u : ℂ).arg with hx
  refine ⟨toIcoMod hp a x, toIcoMod_mem_Ico hp a x, ?_⟩
  rw [(circleExp_eq_iff hp).2 ⟨-toIcoDiv hp a x, (by
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring : toIcoMod hp a x = x + p * ((-toIcoDiv hp a x : ℤ) : ℝ))⟩, hx, ← mul_assoc,
    div_mul_div_cancel₀ hp.ne', div_self Real.two_pi_pos.ne', one_mul, Circle.exp_arg]

/-- Two planes that agree near both ends of an interval make a band. -/
theorem exists_band_of_planes [T2Space X] {f E : ℂ → X} (hf : IsOpenEmbedding f)
    (hE : IsOpenEmbedding E) (h0 : ∀ᶠ z in 𝓝 0, f z = E (5 + z))
    (h1 : ∀ᶠ z in 𝓝 0, f (1 + z) = E (2 + z))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (2 : ℝ) 5, f s ≠ E t) :
    ∃ β : Circle × ℝ → X, IsOpenEmbedding β ∧
      range (fun u => β (u, 0)) =
        (fun t : ℝ => f t) '' Icc 0 1 ∪ (fun t : ℝ => E t) '' Ioo 2 5 := by
  -- the strip over an interval of length four
  let B : ℂ → X := fun z => if z.re ≤ 1 then f z else E (1 + z)
  let q : ℂ → Circle × ℝ := fun z => (Circle.exp (2 * Real.pi / 4 * z.re), z.im)
  have hq : ∀ z, map q (𝓝 z) = 𝓝 (q z) := by
    have h2 : IsLocalHomeomorph fun t : ℝ => Circle.exp (2 * Real.pi / 4 * t) :=
      isLocalHomeomorph_circleExp.comp (Homeomorph.mulLeft₀ _
        (by positivity : 2 * Real.pi / 4 ≠ 0)).isLocalHomeomorph
    have h3 : IsOpenMap q := (h2.isOpenMap.prodMap IsOpenMap.id).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenMap
    have h4 : Continuous q := by fun_prop
    exact fun z => (h4.tendsto z).antisymm (h3.nhds_le z)
  choose τ hτ hτu using exists_circleExp_eq (p := 4) (by norm_num) 0
  rw [zero_add] at hτ
  let β : Circle × ℝ → X := fun p => B ⟨τ p.1, p.2⟩
  have hβ : ∀ z : ℂ, ∀ m : ℤ, z.re + 4 * m ∈ Ico (0 : ℝ) 4 → β (q z) = B (z + 4 * m) := by
    intro z m hm
    obtain ⟨k, hk⟩ := (circleExp_eq_iff (by norm_num)).1 (hτu (Circle.exp (2 * Real.pi / 4 * z.re)))
    obtain rfl : k = m := by
      have h2 := hτ (Circle.exp (2 * Real.pi / 4 * z.re))
      rw [hk] at h2
      have h3 : (k : ℝ) < m + 1 := by linarith [h2.2, hm.1]
      have h4 : (m : ℝ) < k + 1 := by linarith [h2.1, hm.2]
      norm_cast at h3 h4
      omega
    exact congrArg B (Complex.ext (by simpa using hk) (by simp [q]))
  have hβ' : ∀ t ∈ Ico (0 : ℝ) 4, β (Circle.exp (2 * Real.pi / 4 * t), 0) = B t := fun t ht => by
    simpa [q] using hβ t 0 (by simpa using ht)
  -- near the core the map is a plane
  have hloc : ∀ u : Circle, ∃ (z : ℂ) (G : ℂ → X), q z = (u, 0) ∧ IsOpenEmbedding G ∧
      ∀ᶠ w in 𝓝 z, β (q w) = G w := by
    intro u
    have hre : Tendsto Complex.re (𝓝 (τ u : ℂ)) (𝓝 (τ u)) := Complex.continuous_re.tendsto _
    have hz : q (τ u) = (u, 0) := by simp [q, hτu]
    rcases lt_or_ge (τ u) 1 with h | h
    · have h5 : ∀ᶠ w in 𝓝 (τ u : ℂ), w.re < 0 → f w = E (5 + w) := by
        rcases (hτ u).1.eq_or_lt with h6 | h6
        · rw [← h6, Complex.ofReal_zero]
          exact h0.mono fun w hw _ => hw
        · exact (hre.eventually (lt_mem_nhds h6)).mono fun w hw hw' => absurd hw hw'.not_gt
      refine ⟨τ u, f, hz, hf, ?_⟩
      filter_upwards [h5, hre.eventually (gt_mem_nhds h),
        hre.eventually (lt_mem_nhds (neg_one_lt_zero.trans_le (hτ u).1))] with w h5 h7 h8
      rcases lt_or_ge w.re 0 with h9 | h9
      · rw [hβ w 1 ⟨by push_cast; linarith, by push_cast; linarith⟩, h5 h9]
        simp only [B]
        rw [if_neg (by simp; linarith)]
        congr 1
        push_cast
        ring
      · rw [hβ w 0 ⟨by push_cast; linarith, by push_cast; linarith⟩]
        simp [B, h7.le]
    · refine ⟨τ u, fun w => E (1 + w), hz, hE.comp (Homeomorph.addLeft 1).isOpenEmbedding, ?_⟩
      have h5 : ∀ᶠ w in 𝓝 (τ u : ℂ), w.re ≤ 1 → f w = E (1 + w) := by
        rcases h.eq_or_lt with h6 | h6
        · rw [← h6, Complex.ofReal_one]
          filter_upwards [(tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually h1] with w hw _
          calc f w = f (1 + (w - 1)) := by rw [add_sub_cancel]
            _ = E (1 + w) := hw.trans (congrArg E (by simp only [id_eq]; ring))
        · exact (hre.eventually (lt_mem_nhds h6)).mono fun w hw hw' => absurd hw hw'.not_gt
      filter_upwards [h5, hre.eventually (lt_mem_nhds (zero_lt_one.trans_le h)),
        hre.eventually (gt_mem_nhds (hτ u).2)] with w h5 h7 h8
      rw [hβ w 0 ⟨by push_cast; linarith, by push_cast; linarith⟩]
      simp only [B, Int.cast_zero, mul_zero, add_zero]
      split_ifs with h9
      exacts [h5 h9, rfl]
  have hnhds : ∀ u : Circle, ∀ᶠ p in 𝓝 (u, (0 : ℝ)), map β (𝓝 p) = 𝓝 (β p) := by
    intro u
    obtain ⟨z, G, hz, hG, hGz⟩ := hloc u
    rw [← hz, ← hq, eventually_map]
    filter_upwards [hGz.eventually_nhds] with w hw
    rw [← hq, map_map, hw.self_of_nhds, ← hG.map_nhds_eq]
    exact map_congr hw
  have hinj : ∀ u : Circle, ∃ U ∈ 𝓝 (u, (0 : ℝ)), InjOn β U := by
    intro u
    obtain ⟨z, G, hz, hG, hGz⟩ := hloc u
    refine ⟨q '' {w | β (q w) = G w}, ?_, ?_⟩
    · rw [← hz, ← hq]
      exact image_mem_map hGz
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
      rw [hG.injective (hv.symm.trans (h.trans hw))]
  have hB : ∀ t : ℝ, B t = if t ≤ 1 then f t else E (1 + t : ℝ) := fun t => by simp [B]
  have hcore : InjOn β (univ ×ˢ {0}) := by
    rintro ⟨u, _⟩ ⟨-, rfl⟩ ⟨v, _⟩ ⟨-, rfl⟩ h
    have h2 : B (τ u) = B (τ v) := h
    suffices h3 : τ u = τ v by rw [← hτu u, h3, hτu]
    rw [hB, hB] at h2
    have hmem : ∀ u, ¬ τ u ≤ 1 → 1 + τ u ∈ Ioo (2 : ℝ) 5 := fun u hu =>
      ⟨by linarith [not_le.1 hu], by linarith [(hτ u).2]⟩
    split_ifs at h2 with h3 h4 h4
    · exact Complex.ofReal_injective (hf.injective h2)
    · exact absurd h2 (hd _ ⟨(hτ u).1, h3⟩ _ (hmem v h4))
    · exact absurd h2.symm (hd _ ⟨(hτ v).1, h4⟩ _ (hmem u h3))
    · exact add_left_cancel (Complex.ofReal_injective (hE.injective h2))
  obtain ⟨N, hN, hNi⟩ := hcore.exists_mem_nhdsSet (isCompact_univ.prod isCompact_singleton)
    (by
      rintro ⟨u, t⟩ ⟨-, rfl⟩
      exact (hnhds u).self_of_nhds.le)
    (by
      rintro ⟨u, t⟩ ⟨-, rfl⟩
      exact hinj u)
  obtain ⟨j, hj, hjW, hj0⟩ := FurtherTheory.CutPieces.exists_thin_annulus
    (IsOpenEmbedding.id (X := Circle × ℝ)) (W := interior (N ∩ {p | map β (𝓝 p) = 𝓝 (β p)}))
    isOpen_interior fun u => mem_interior_iff_mem_nhds.2
      (inter_mem (mem_nhdsSet_iff_forall.1 hN _ ⟨mem_univ u, rfl⟩) (hnhds u))
  have hjN : ∀ p, j p ∈ N ∩ {p | map β (𝓝 p) = 𝓝 (β p)} := fun p =>
    interior_subset (hjW (mem_range_self p))
  have hmap : ∀ p, map (β ∘ j) (𝓝 p) = 𝓝 (β (j p)) := fun p => by
    rw [← map_map, hj.map_nhds_eq, (hjN p).2]
  refine ⟨β ∘ j, .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun p => (hmap p).le)
    (fun p p' h => hj.injective (hNi (hjN p).1 (hjN p').1 h))
    (isOpenMap_iff_nhds_le.2 fun p => (hmap p).ge), ?_⟩
  ext x
  simp only [mem_range, comp_apply, hj0, id_eq]
  constructor
  · rintro ⟨u, rfl⟩
    have h2 : β (u, 0) = B (τ u) := rfl
    rw [h2, hB]
    split_ifs with h3
    · exact Or.inl ⟨_, ⟨(hτ u).1, h3⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨by linarith [not_le.1 h3], by linarith [(hτ u).2]⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨_, (hβ' t ⟨ht.1, by linarith [ht.2]⟩).trans (by rw [hB, if_pos ht.2])⟩
    · refine ⟨_, (hβ' (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans ?_⟩
      rw [hB, if_neg (by linarith [ht.1]), add_sub_cancel]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) 1 M]

omit [T2Space M] in
/-- In an oriented surface two embedded planes do not agree near one point and up to a reflection
near another. -/
private theorem not_eventually_reflection (o : Manifold.Orientation (𝓡 2) M) {f E : ℂ → M}
    (hf : IsOpenEmbedding f) (hE : IsOpenEmbedding E) {a b a' b' : ℂ}
    (h0 : ∀ᶠ z in 𝓝 0, f (a + z) = E (b + z)) (h1 : ∀ᶠ z in 𝓝 0, f (a' + z) = E (b' + conj z)) :
    False := by
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let C : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    SphereDegree.coordReflection 1
  have hC : ∀ v, R (C v) = conj (R v) := fun v => by
    simp [R, C, SphereDegree.coordReflection_apply]
  have hR : Tendsto R (𝓝 0) (𝓝 0) := by simpa using R.continuous.tendsto 0
  have hF : ∀ {f : ℂ → M}, IsOpenEmbedding f → ∃ s : ℤ, ∀ v, o.HasLocalSign (f ∘ R) v s := by
    intro f hf
    have hc := (hf.continuous.comp R.continuous).continuousOn (s := univ)
    have hi := (hf.injective.comp R.injective).injOn (s := univ)
    obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign le_rfl o isOpen_univ hc hi
      (mem_univ 0)
    exact ⟨s, fun v => hs.of_isPreconnected le_rfl isOpen_univ hc hi isPreconnected_univ
      subset_rfl (mem_univ _) (mem_univ v)⟩
  obtain ⟨s, hs⟩ := hF hf
  obtain ⟨t, ht⟩ := hF hE
  have key : ∀ (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (d : ℤ) (a b : ℂ),
      (d = 1 ∧ 0 < LinearMap.det L.toLinearEquiv.toLinearMap ∨
        d = -1 ∧ LinearMap.det L.toLinearEquiv.toLinearMap < 0) →
      (∀ᶠ v in 𝓝 0, f (a + R v) = E (b + R (L v))) → s = d * t := by
    intro L d a b hd h
    have h2 := (ht (L.toContinuousLinearEquiv 0 + R.symm b)).comp_linear_add
      L.toContinuousLinearEquiv (R.symm b) hd
    have h3 := (hs (ContinuousLinearEquiv.refl ℝ _ 0 + R.symm a)).comp_linear_add (.refl ℝ _)
      (R.symm a) (d := 1) (Or.inl ⟨rfl, by
        show 0 < LinearMap.det (LinearMap.id (M := EuclideanSpace ℝ (Fin 2)))
        simp⟩)
    have h4 : IsOpenEmbedding fun v => (f ∘ R) (ContinuousLinearEquiv.refl ℝ _ v + R.symm a) :=
      (hf.comp R.toHomeomorph.isOpenEmbedding).comp (Homeomorph.addRight _).isOpenEmbedding
    refine (one_mul s).symm.trans (h3.unique isOpen_univ h4.continuous.continuousOn
      h4.injective.injOn (mem_univ 0) (h2.congr (h.mono fun v hv => ?_)))
    simpa [add_comm] using hv.symm
  have h2 := key (.refl ℝ _) 1 a b (Or.inl ⟨rfl, by
    show 0 < LinearMap.det (LinearMap.id (M := EuclideanSpace ℝ (Fin 2)))
    simp⟩) (hR.eventually h0)
  have h3 := key C (-1) a' b' (Or.inr ⟨rfl, by
    have := SphereDegree.det_coordReflection (1 : Fin 2)
    show LinearMap.det (C.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) < 0
    rw [this]
    norm_num⟩) ((hR.eventually h1).mono fun v hv => by rw [hC, hv])
  rcases (ht 0).eq_one_or_neg_one with rfl | rfl <;> omega

/-- **A band about a circle.**  An embedded circle of an oriented surface is the middle circle of a
band. -/
theorem exists_band_of_circle (o : Manifold.Orientation (𝓡 2) M) {γ : Circle → M}
    (hγ : IsEmbedding γ) :
    ∃ β : Circle × ℝ → M, IsOpenEmbedding β ∧ ∀ u, β (u, 0) = γ u := by
  have hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M ℂ, x ∈ e.source := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph, by simp⟩
  -- the circle as a curve of period six
  let c : ℝ → M := fun t => γ (Circle.exp (2 * Real.pi / 6 * t))
  have hc : Continuous c := hγ.continuous.comp (by fun_prop)
  have hcc : ∀ {s t}, c s = c t ↔ ∃ m : ℤ, s = t + 6 * m := hγ.injective.eq_iff.trans
    (circleExp_eq_iff (by norm_num))
  have hci : ∀ {a b}, b < a + 6 → InjOn c (Icc a b) := by
    intro a b hab s hs t ht h
    obtain ⟨m, hm⟩ := hcc.1 h
    obtain rfl : m = 0 := by
      have h3 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
      have h4 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
      norm_cast at h3 h4
      omega
    simpa using hm
  obtain ⟨E, hE, hEc⟩ := exists_plane_of_arc hM (c := c) (a := 1) (b := 6) (by norm_num)
    hc.continuousOn (hci (by norm_num))
  obtain ⟨f, κ, hf, hκ, hf0, hf1, himg⟩ := exists_arcChart hM (E₀ := fun z => E (5 + z))
    (E₁ := fun z => E (2 - z)) (hE.comp (Homeomorph.addLeft 5).isOpenEmbedding)
    (hE.comp (Homeomorph.subLeft 2).isOpenEmbedding) (γ := c) hc.continuousOn (hci (by norm_num))
    (fun x hx => by
      have h := hEc (5 + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      push_cast at h
      exact (hcc.2 ⟨-1, by push_cast; ring⟩).trans h.symm)
    (fun x hx => by
      have h := hEc (2 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      push_cast at h
      exact h.symm)
  have hf1' : ∀ᶠ z in 𝓝 0, f (1 + z) = E (2 - κ (-z)) := by
    have h : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℂ)
    filter_upwards [h.eventually hf1] with z hz
    rwa [sub_neg_eq_add] at hz
  obtain rfl : κ = .refl ℂ := hκ.resolve_right fun h =>
    not_eventually_reflection o hf hE (a := 0) (b := 5) (a' := 1) (b' := 2) (by simpa using hf0)
      (hf1'.mono fun z hz => by simpa [h] using hz)
  replace hf1' : ∀ᶠ z in 𝓝 0, f (1 + z) = E (2 + z) := hf1'.mono fun z hz => by simpa using hz
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (2 : ℝ) 5, f s ≠ E t := by
    intro s hs t ht h
    obtain ⟨r, hr, hrs⟩ := himg.subset ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [← hrs, hEc t ⟨by linarith [ht.1], by linarith [ht.2]⟩] at h
    obtain ⟨m, hm⟩ := hcc.1 h
    have h3 : (m : ℝ) < 0 := by linarith [hr.2, ht.1]
    have h4 : (-1 : ℝ) < m := by linarith [hr.1, ht.2]
    norm_cast at h3 h4
    omega
  obtain ⟨β, hβ, hr⟩ := exists_band_of_planes hf hE hf0 hf1' hd
  have hr' : range (fun u => β (u, 0)) = range γ := by
    rw [← image_image f, himg] at hr
    refine hr.trans (Subset.antisymm ?_ ?_)
    · rintro x (⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨_, (hEc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm⟩]
    · rintro _ ⟨u, rfl⟩
      obtain ⟨t, ht, rfl⟩ := exists_circleExp_eq (p := 6) (by norm_num) (-1) u
      rcases le_or_gt t 2 with h | h
      · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨h, by linarith [ht.2]⟩, hEc t ⟨by linarith, by linarith [ht.2]⟩⟩
  have hδ : IsEmbedding fun u => β (u, 0) :=
    ((hβ.continuous.comp (by fun_prop)).isClosedEmbedding fun u v h =>
      congrArg Prod.fst (hβ.injective h)).isEmbedding
  let H : Circle ≃ₜ Circle := (hγ.toHomeomorph.trans (.setCongr hr'.symm)).trans
    hδ.toHomeomorph.symm
  refine ⟨β ∘ H.prodCongr (.refl ℝ), hβ.comp (H.prodCongr (.refl ℝ)).isOpenEmbedding, fun u => ?_⟩
  exact congrArg Subtype.val (hδ.toHomeomorph.apply_symm_apply _)

end FurtherProofs.InstantonKnot
