/-
A surface transverse to the unit sphere made a cone over its trace near the sphere.
-/
import Canon.Lemmas.FurtherNotions.Models.Twist.Collared.Germ

/-!
# Straightening across the unit sphere

A surface of four-space that meets the unit sphere transversely, in interior points, along a
finite family of closed curves is carried by a family of diffeomorphisms supported near the
sphere, which fixes the sphere and keeps the ball, to a surface which is the cone over those
curves in a shell around the sphere.

Near a point the surface has the coordinates `(⟪w, x⟫, ‖x‖²)` for a vector `w` of its plane
tangent to the sphere, so it has a retraction `P` keeping the norm; on the sphere `P` takes its
values in the curves, and `x ↦ x + (‖P x‖ • R (P x / ‖P x‖) - P x)`, with `R` a retraction onto
the curves, is the germ of the straightening.

## Main results

* `FloerLinks.LinkedBall.exists_retraction_onto_curves`: the retraction onto the curves.
* `FloerLinks.LinkedBall.exists_germ_straightening`: the germ at a point.
* `FloerLinks.LinkedBall.exists_surface_straightening`: the family.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Filter Module Manifold

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {c : Fin n → ℝ → E4}

/-- A finite family of disjointly embedded closed curves has a smooth retraction of a
neighbourhood onto it. -/
theorem exists_retraction_onto_curves (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hper : ∀ i, Periodic (c i) (2 * Real.pi)) (hne : ∀ i t, deriv (c i) t ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ (U : Set E4) (R : E4 → E4), IsOpen U ∧ (⋃ i, range (c i)) ⊆ U ∧ ContDiffOn ℝ ∞ R U ∧
      (∀ x ∈ U, R x ∈ ⋃ i, range (c i)) ∧ ∀ x ∈ ⋃ i, range (c i), R x = x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, id, isOpen_empty, by simp, contDiffOn_empty, fun x hx => hx.elim,
      fun x hx => by simp at hx⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ι : Sheets (Fin n) Circle → E4 := fun q =>
    circleDescent (c (Sheets.index q)) (Sheets.proj q)
  have hloc : ∀ q : Sheets (Fin n) Circle, ContMDiffAt (𝓡 1) (𝓡 4) ∞ ι q ∧
      mfderiv (𝓡 1) (𝓡 4) ι q =
        (mfderiv (𝓡 1) (𝓡 4) (circleDescent (c (Sheets.index q))) (Sheets.proj q)).comp
          (mfderiv (𝓡 1) (𝓡 1) (Sheets.proj : Sheets (Fin n) Circle → Circle) q) := fun q => by
    have hP : ContMDiff (𝓡 1) (𝓡 1) ∞ (Sheets.proj : Sheets (Fin n) Circle → Circle) :=
      Sheets.isLocalDiffeomorph_proj.contMDiff
    have hf : ∀ i, ContMDiff (𝓡 1) (𝓡 4) ∞ (circleDescent (c i)) := fun i =>
      contMDiff_circleDescent_of_contDiff (hc i) (hper i)
    have hev : ι =ᶠ[𝓝 q] circleDescent (c (Sheets.index q)) ∘ Sheets.proj := by
      filter_upwards [(Sheets.isOpen_index (Sheets.index q)).mem_nhds rfl] with q' hq'
      simp only [ι, hq', comp_apply]
    refine ⟨(((hf _).comp hP) q).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq]
    exact mfderiv_comp q (((hf _).mdifferentiable (by simp)) _)
      ((hP.mdifferentiable (by simp)) _)
  have hι : ContMDiff (𝓡 1) (𝓡 4) ∞ ι := fun q => (hloc q).1
  have hi : Injective ι := fun q q' h => by
    obtain ⟨e, k, hk⟩ := hinj _ _ _ _ h
    refine (Sheets.mk_index_proj q).symm.trans ?_
    rw [e, ← Circle.exp_arg (Sheets.proj q), (circleExp_eq_iff_sub _ _).2 ⟨k, hk⟩,
      Circle.exp_arg, Sheets.mk_index_proj]
  have hd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 4) ι q) := fun q => by
    rw [(hloc q).2]
    have h1 := (forall_mfderiv_circleDescent_ne_zero_iff (hc (Sheets.index q)) (hper _)).2
      (hne _) (Sheets.proj q)
    have hp := ((Sheets.isLocalDiffeomorph_proj (I := 𝓡 1) (n := ∞)
      q).mfderivToContinuousLinearEquiv (by simp)).injective
    refine fun a b hab => hp (?_ : _ = _)
    let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] E4 :=
      mfderiv (𝓡 1) (𝓡 4) (circleDescent (c (Sheets.index q))) (Sheets.proj q)
    have hD : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun x hx => ?_
      by_contra hx0
      refine h1 (show D = 0 from ContinuousLinearMap.ext fun y => ?_)
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hx0 y
      rw [map_smul, hx, smul_zero, zero_apply]
    exact hD hab
  obtain ⟨U, r, hU, hr, hmem, hinv⟩ := exists_smooth_retraction_of_embedding hι hi hd
  have hval : ∀ i t, ι (Sheets.mk i (Circle.exp t)) = c i t := fun i t =>
    circleDescent_exp (hper i) t
  refine ⟨U, ι ∘ r, hU, iUnion_subset fun i => ?_,
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hr),
    fun x _ => mem_iUnion.2 ⟨Sheets.index (r x), _, rfl⟩, fun x hx => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hval i t ▸ hmem _
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [← hval i t, comp_apply, hinv]

/-- Points of the curves near one of them have parameters near its parameter. -/
theorem eventually_parameter_near (hc : ∀ i, Continuous (c i))
    (hper : ∀ i, Periodic (c i) (2 * Real.pi))
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (i : Fin n) (t₀ : ℝ) {B : Set ℝ} (hB : B ∈ 𝓝 t₀) :
    ∀ᶠ x in 𝓝 (c i t₀), x ∈ ⋃ j, range (c j) → ∃ t ∈ B, c i t = x := by
  let K : Set (Fin n × ℝ) :=
    (univ : Set (Fin n)) ×ˢ Icc (t₀ - Real.pi) (t₀ + Real.pi) \ {i} ×ˢ interior B
  let G : Fin n × ℝ → E4 := fun p => c p.1 p.2
  have hG : Continuous G := continuous_prod_of_discrete_left.2 hc
  have hK : IsCompact K :=
    (finite_univ.isCompact.prod isCompact_Icc).diff (isOpen_discrete _ |>.prod isOpen_interior)
  have hnot : c i t₀ ∉ G '' K := by
    rintro ⟨⟨j, t⟩, ⟨⟨-, ht⟩, hn⟩, e⟩
    obtain ⟨rfl, k, hk⟩ := hinj j i t t₀ e
    have hπ := Real.pi_pos
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← abs_mul, ← hk, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have h2 : |(k : ℝ)| < 1 := by nlinarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    simp only [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact hn ⟨rfl, hk ▸ mem_interior_iff_mem_nhds.2 hB⟩
  filter_upwards [(hK.image hG).isClosed.isOpen_compl.mem_nhds hnot] with x hx hxL
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxL
  obtain ⟨t', ht', e⟩ := (hper j).exists_mem_Ico (by positivity : (0 : ℝ) < 2 * Real.pi) t
    (t₀ - Real.pi)
  by_cases h : (j, t') ∈ ({i} : Set (Fin n)) ×ˢ interior B
  · obtain ⟨rfl, h2⟩ := h
    exact ⟨t', interior_subset h2, e.symm⟩
  · exact absurd ⟨(j, t'), ⟨⟨mem_univ _, ht'.1, by linarith [ht'.2]⟩, h⟩, e.symm⟩ hx

variable {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {ι : S → E4}

/-- A surface near an interior point, as the image of an open set of the plane, on which it has
the differential of its parametrisation. -/
theorem exists_plane_chart (hι : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ι) (hinj : Injective ι) {s₀ : S}
    (hs₀ : (𝓡∂ 2).IsInteriorPoint s₀) :
    ∃ (g : E2 → E4) (a : E2) (O : Set E2), IsOpen O ∧ a ∈ O ∧ ContDiffOn ℝ ∞ g O ∧ g a = ι s₀ ∧
      (∀ z, fderiv ℝ g a z = (mfderiv (𝓡∂ 2) (𝓡 4) ι s₀ z : E4)) ∧ (∀ u, g u ∈ range ι) ∧
      ∀ O' ⊆ O, IsOpen O' → a ∈ O' → ∀ᶠ x in 𝓝 (ι s₀), x ∈ range ι → x ∈ g '' O' := by
  set e := extChartAt (𝓡∂ 2) s₀ with he
  let g : E2 → E4 := ι ∘ e.symm
  have ha : e s₀ ∈ interior e.target := by
    obtain ⟨U, hU, haU, hUt⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) s₀)
    exact mem_interior.2 ⟨U ∩ interior (range (𝓡∂ 2)),
      fun x hx => hUt ⟨hx.1, interior_subset hx.2⟩, hU.inter isOpen_interior, haU, hs₀⟩
  have hg : ContDiffOn ℝ ∞ g (interior e.target) :=
    (contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm s₀))).mono
      interior_subset
  have hga : g (e s₀) = ι s₀ := congrArg ι (e.left_inv (mem_extChartAt_source s₀))
  refine ⟨g, e s₀, interior e.target, isOpen_interior, ha, hg, hga, fun z => ?_,
    fun u => mem_range_self _, fun O' hO' hO'o haO' => ?_⟩
  · have h := ((hι s₀).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at h
    let D : E2 →L[ℝ] E4 := mfderiv (𝓡∂ 2) (𝓡 4) ι s₀
    have hd : HasFDerivAt g D (e s₀) := h.hasFDerivAt (mem_interior_iff_mem_nhds.1 hs₀)
    exact DFunLike.congr_fun hd.fderiv z
  · have hW : IsOpen (e.source ∩ e ⁻¹' O') :=
      (continuousOn_extChartAt s₀).isOpen_inter_preimage (isOpen_extChartAt_source s₀) hO'o
    obtain ⟨B, hB, hBW⟩ :=
      (hι.continuous.isClosedEmbedding hinj).isEmbedding.isInducing.isOpen_iff.1 hW
    have hs : s₀ ∈ ι ⁻¹' B := hBW ▸ ⟨mem_extChartAt_source s₀, haO'⟩
    filter_upwards [hB.mem_nhds hs] with x hx
    rintro ⟨s, rfl⟩
    obtain ⟨hs', hsO⟩ : s ∈ e.source ∩ e ⁻¹' O' := by rw [← hBW]; exact hx
    exact ⟨e s, hsO, congrArg ι (e.left_inv hs')⟩

variable {L U : Set E4} {R : E4 → E4}

/-- **The germ of the straightening at a point.**  Near a point where the surface crosses the
sphere there is a smooth map which fixes the sphere, pushes outwards and sends the surface to the
retracted points of its trace, scaled by the norm. -/
theorem exists_germ_straightening (hι : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ι) (hinj : Injective ι)
    (hL : range ι ∩ sphere 0 1 = L) (hU : IsOpen U) (hLU : L ⊆ U) (hR : ContDiffOn ℝ ∞ R U)
    (hRL : ∀ x ∈ U, R x ∈ L) (hfix : ∀ x ∈ L, R x = x) {s₀ : S}
    (hs₀ : (𝓡∂ 2).IsInteriorPoint s₀) (hd : Injective (mfderiv (𝓡∂ 2) (𝓡 4) ι s₀))
    (h1 : ‖ι s₀‖ = 1)
    (htr : ∃ v : E2, ⟪ι s₀, (mfderiv (𝓡∂ 2) (𝓡 4) ι s₀ v : E4)⟫ ≠ 0) :
    ∃ (O : Set E4) (G : E4 → E4), IsOpen O ∧ ι s₀ ∈ O ∧ ContDiffOn ℝ ∞ G O ∧
      (∀ x ∈ O ∩ sphere 0 1, G x = x) ∧
      (∀ x ∈ O ∩ sphere 0 1, 0 < ⟪x, fderiv ℝ G x x⟫) ∧
      ∀ x ∈ O ∩ range ι, G x = ‖x‖ • R (‖x‖⁻¹ • x) := by
  obtain ⟨g, a, O₀, hO₀, haO, hg, hga, hder, hgS, hcar⟩ := exists_plane_chart hι hinj hs₀
  set q := ι s₀ with hq
  have hgd : HasFDerivAt g (fderiv ℝ g a) a :=
    ((hg.contDiffAt (hO₀.mem_nhds haO)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨v, hv⟩ := htr
  -- a vector of the plane tangent to the sphere
  let f : E2 →L[ℝ] ℝ := (innerSL ℝ q).comp (fderiv ℝ g a)
  have hf : ∀ z, f z = ⟪q, fderiv ℝ g a z⟫ := fun z => rfl
  obtain ⟨z₀, hz₀, hz₀ne⟩ : ∃ z, f z = 0 ∧ z ≠ 0 := by
    obtain ⟨z, hz, hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := (f : E2 →ₗ[ℝ] ℝ)) (by simp))
    exact ⟨z, hz, hz'⟩
  set w := fderiv ℝ g a z₀ with hw
  have hwne : w ≠ 0 := fun h0 => hz₀ne (hd ((hder z₀).symm.trans (h0.trans (map_zero _).symm)))
  let ψ : E2 → ℝ × ℝ := fun u => (⟪w, g u⟫, ‖g u‖ ^ 2)
  let ψ' : E2 →L[ℝ] ℝ × ℝ :=
    (((innerSL ℝ w).comp (fderiv ℝ g a))).prod ((2 : ℕ) • (innerSL ℝ q).comp (fderiv ℝ g a))
  have hψ : ContDiffOn ℝ ∞ ψ O₀ :=
    ((innerSL ℝ w).contDiff.comp_contDiffOn hg).prodMk (hg.norm_sq ℝ)
  have hψd : HasFDerivAt ψ ψ' a := by
    have h2 := hgd.norm_sq
    rw [hga] at h2
    exact ((innerSL ℝ w).hasFDerivAt.comp a hgd).prodMk h2
  have hsurj : Surjective ψ' := by
    rintro ⟨α, β⟩
    have hv' : f v ≠ 0 := by rw [hf, hder]; exact hv
    have hww : ⟪w, w⟫ ≠ 0 := (real_inner_self_pos.2 hwne).ne'
    set b := β / (2 * f v) with hb
    have hz : ⟪q, w⟫ = 0 := hz₀
    refine ⟨((α - b * ⟪w, fderiv ℝ g a v⟫) / ⟪w, w⟫) • z₀ + b • v, Prod.ext ?_ ?_⟩
    · simp only [ψ', map_add, map_smul, Prod.fst_add, Prod.smul_fst,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← hw,
        smul_eq_mul]
      rw [div_mul_cancel₀ _ hww]
      ring
    · have e : (2 : ℝ) * (b * f v) = β := by rw [hb]; field_simp
      simp only [ψ', map_add, map_smul, Prod.snd_add, Prod.smul_snd,
        ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, ← hw, hz, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_zero,
        zero_add]
      rw [hf] at e
      linarith
  have hfin : finrank ℝ E2 = finrank ℝ (ℝ × ℝ) := by simp
  let eψ : E2 ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective (ψ' : E2 →ₗ[ℝ] ℝ × ℝ)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj,
      hsurj⟩).toContinuousLinearEquiv
  have heψ : (eψ : E2 →L[ℝ] ℝ × ℝ) = ψ' := ContinuousLinearMap.ext fun _ => rfl
  obtain ⟨Γ, haΓ, hΓO, hΓψ, -, hΓs⟩ :=
    exists_openPartialHomeomorph_contDiffOn hO₀ haO hψ (heψ ▸ hψd)
  -- the retraction onto the surface
  let coord : E4 → ℝ × ℝ := fun x => (⟪w, x⟫, ‖x‖ ^ 2)
  have hcoord : ContDiff ℝ ∞ coord := (innerSL ℝ w).contDiff.prodMk (contDiff_norm_sq ℝ)
  let A : Set E4 := coord ⁻¹' Γ.target
  have hA : IsOpen A := Γ.open_target.preimage hcoord.continuous
  let P : E4 → E4 := fun x => g (Γ.symm (coord x))
  have hP : ContDiffOn ℝ ∞ P A :=
    hg.comp (hΓs.comp hcoord.contDiffOn fun x hx => hx) fun x hx => hΓO (Γ.map_target hx)
  have hPn : ∀ x ∈ A, ‖P x‖ = ‖x‖ := fun x hx => by
    have h := hΓψ (Γ.symm (coord x))
    rw [Γ.right_inv hx] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (congrArg Prod.snd h).symm
  have hfixP : ∀ u ∈ Γ.source, g u ∈ A ∧ P (g u) = g u := fun u hu => by
    have h : coord (g u) = Γ u := (hΓψ u).symm
    exact ⟨show coord (g u) ∈ Γ.target from h ▸ Γ.map_source hu,
      by simp only [P, h, Γ.left_inv hu]⟩
  obtain ⟨hqA, hPq⟩ : q ∈ A ∧ P q = q := hga ▸ hfixP a haΓ
  let hat : E4 → E4 := fun x => ‖x‖⁻¹ • x
  have hhat : ∀ x : E4, x ≠ 0 → ContDiffAt ℝ ∞ hat x := fun x hx =>
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
  let W : Set E4 := {y | y ≠ 0 ∧ hat y ∈ U}
  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    filter_upwards [eventually_ne_nhds hy.1,
      (hhat y hy.1).continuousAt.preimage_mem_nhds (hU.mem_nhds hy.2)] with z h1 h2
    exact ⟨h1, h2⟩
  have hqL : q ∈ L := hL ▸ ⟨mem_range_self s₀, mem_sphere_zero_iff_norm.2 h1⟩
  have hqW : q ∈ W := ⟨norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero),
    by rw [show hat q = q by simp [hat, h1]]; exact hLU hqL⟩
  let O₁ : Set E4 := A ∩ P ⁻¹' W
  have hO₁ : IsOpen O₁ := hP.continuousOn.isOpen_inter_preimage hA hW
  let target : E4 → E4 := fun y => ‖y‖ • R (hat y)
  have htarget : ContDiffOn ℝ ∞ target W := fun y hy =>
    ((contDiffAt_norm ℝ hy.1).smul
      ((hR.contDiffAt (hU.mem_nhds hy.2)).comp y (hhat y hy.1))).contDiffWithinAt
  let G : E4 → E4 := fun x => x + (target (P x) - P x)
  have hG : ContDiffOn ℝ ∞ G O₁ := contDiffOn_id.add
    ((htarget.comp (hP.mono inter_subset_left) fun x hx => hx.2).sub (hP.mono inter_subset_left))
  have hGsph : ∀ x ∈ O₁ ∩ sphere 0 1, G x = x := fun x hx => by
    have hn : ‖P x‖ = 1 := (hPn x hx.1.1).trans (mem_sphere_zero_iff_norm.1 hx.2)
    have hPL : P x ∈ L := hL ▸
      ⟨hgS _, mem_sphere_zero_iff_norm.2 hn⟩
    simp [G, target, hat, hn, hfix _ hPL]
  obtain ⟨B, hB, hBo, hqB⟩ := _root_.eventually_nhds_iff.1 (hcar Γ.source hΓO Γ.open_source haΓ)
  have hGsurf : ∀ x ∈ O₁ ∩ B, x ∈ range ι → G x = target x := fun x hx hxS => by
    obtain ⟨u, hu, rfl⟩ := hB x hx.2 hxS
    simp only [G, (hfixP u hu).2, add_sub_cancel]
  have hqO₁ : q ∈ O₁ := ⟨hqA, show P q ∈ W by rw [hPq]; exact hqW⟩
  have hGd : DifferentiableAt ℝ G q :=
    (hG.contDiffAt (hO₁.mem_nhds hqO₁)).differentiableAt (by simp)
  have hGq : G q = q := hGsph q ⟨hqO₁, mem_sphere_zero_iff_norm.2 h1⟩
  have hnormL : ∀ x ∈ L, ‖x‖ = 1 := fun x hx => by
    rw [← hL] at hx
    exact mem_sphere_zero_iff_norm.1 hx.2
  -- pushing outwards at the point
  have hpush : ⟪q, fderiv ℝ G q q⟫ = 1 := by
    have hGg : HasFDerivAt (fun u => G (g u)) ((fderiv ℝ G q).comp (fderiv ℝ g a)) a := by
      have h : HasFDerivAt G (fderiv ℝ G q) (g a) := by rw [hga]; exact hGd.hasFDerivAt
      exact h.comp a hgd
    have hev : (fun u => ‖G (g u)‖ ^ 2) =ᶠ[𝓝 a] fun u => ‖g u‖ ^ 2 := by
      filter_upwards [hgd.continuousAt.preimage_mem_nhds
        ((hO₁.inter hBo).mem_nhds (by rw [hga]; exact ⟨hqO₁, hqB⟩)),
        Γ.open_source.mem_nhds haΓ] with u hu huΓ
      have hgW : g u ∈ W := (hfixP u huΓ).2 ▸ hu.1.2
      rw [hGsurf (g u) hu (hgS _)]
      simp [target, norm_smul, hnormL _ (hRL _ hgW.2)]
    have he := DFunLike.congr_fun
      (hGg.norm_sq.unique (hgd.norm_sq.congr_of_eventuallyEq hev)) v
    have he' : ⟪q, fderiv ℝ G q (fderiv ℝ g a v)⟫ = ⟪q, fderiv ℝ g a v⟫ := by
      simpa [hga, hGq] using he
    have hperp : ⟪q, fderiv ℝ g a v - ⟪q, fderiv ℝ g a v⟫ • q⟫ = 0 := by
      simp [inner_sub_right, real_inner_smul_right, h1]
    have hfx := Lasagna.fderiv_eq_self_of_eventually_fix_sphere hGd
      (eventually_of_mem (hO₁.mem_nhds hqO₁) fun y hy hys => hGsph y ⟨hy, hys⟩) h1 hperp
    rw [map_sub, map_smul] at hfx
    have h := congrArg (fun z => ⟪q, z⟫) hfx
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h1, one_pow,
      mul_one, sub_self] at h
    have hv' : ⟪q, fderiv ℝ g a v⟫ ≠ 0 := by rw [hder]; exact hv
    have := mul_left_cancel₀ hv' (show ⟪q, fderiv ℝ g a v⟫ * ⟪q, fderiv ℝ G q q⟫ =
      ⟪q, fderiv ℝ g a v⟫ * 1 by linarith)
    exact this
  have hc : ContinuousOn (fun x => ⟪x, fderiv ℝ G x x⟫) O₁ :=
    continuousOn_id.inner ((hG.continuousOn_fderiv_of_isOpen hO₁ (by simp)).clm_apply
      continuousOn_id)
  refine ⟨(O₁ ∩ B) ∩ (O₁ ∩ (fun x => ⟪x, fderiv ℝ G x x⟫) ⁻¹' Ioi 0), G,
    (hO₁.inter hBo).inter (hc.isOpen_inter_preimage hO₁ isOpen_Ioi),
    ⟨⟨hqO₁, hqB⟩, hqO₁, show 0 < ⟪q, fderiv ℝ G q q⟫ by rw [hpush]; exact one_pos⟩,
    hG.mono fun x hx => hx.1.1, fun x hx => hGsph x ⟨hx.1.1.1, hx.2⟩, fun x hx => hx.1.2.2,
    fun x hx => hGsurf x hx.1.1 hx.2⟩

/-- **Straightening across the sphere.**  A surface meeting the unit sphere transversely, at
interior points, in a family of closed curves is carried, by a family supported near the sphere
which fixes the sphere and keeps the ball, to one which is the cone over the curves in a shell
around the sphere. -/
theorem exists_surface_straightening (hι : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ι) (hinj : Injective ι)
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) ι s))
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hper : ∀ i, Periodic (c i) (2 * Real.pi))
    (hne : ∀ i t, deriv (c i) t ≠ 0)
    (hcinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hL : range ι ∩ sphere 0 1 = ⋃ i, range (c i))
    (hint : ∀ s, ‖ι s‖ = 1 → (𝓡∂ 2).IsInteriorPoint s)
    (htr : ∀ s, ‖ι s‖ = 1 → ∃ v : E2, ⟪ι s, (mfderiv (𝓡∂ 2) (𝓡 4) ι s v : E4)⟫ ≠ 0)
    {O : Set E4} (hO : IsOpen O) (hSO : sphere (0 : E4) 1 ⊆ O) :
    ∃ Θ : ℝ → E4 → E4, IsSupportedFamily O Θ ∧ (∀ t, ∀ y ∈ sphere (0 : E4) 1, Θ t y = y) ∧
      (∀ t x, Θ t x ∈ closedBall (0 : E4) 1 ↔ x ∈ closedBall (0 : E4) 1) ∧
      ∃ a ∈ Ioo (0 : ℝ) 1, ∀ x : E4, |‖x‖ - 1| < a →
        (x ∈ Θ 1 '' range ι ↔ ‖x‖⁻¹ • x ∈ ⋃ i, range (c i)) := by
  set L := ⋃ i, range (c i) with hLdef
  obtain ⟨U, R, hU, hLU, hR, hRL, hfix⟩ := exists_retraction_onto_curves hc hper hne hcinj
  have hLC : IsCompact L := hL ▸ (isCompact_range hι.continuous).inter_right isClosed_sphere
  have hL1 : ∀ p ∈ L, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hL.symm.subset hp).2
  have hloc : ∀ p ∈ L, ∃ (O : Set E4) (G : E4 → E4), IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ G O ∧
      (∀ x ∈ O ∩ sphere 0 1, G x = x) ∧ (∀ x ∈ O ∩ sphere 0 1, 0 < ⟪x, fderiv ℝ G x x⟫) ∧
      ∀ x ∈ O ∩ range ι, G x = ‖x‖ • R (‖x‖⁻¹ • x) := by
    intro p hp
    obtain ⟨s, rfl⟩ := (hL.symm.subset hp).1
    exact exists_germ_straightening hι hinj hL hU hLU hR hRL hfix (hint s (hL1 _ hp)) (hd s)
      (hL1 _ hp) (htr s (hL1 _ hp))
  choose! O' G hO' hpO hG hGfix hGpos hGval using hloc
  obtain ⟨t, htC, ht, hcover⟩ := hLC.elim_finite_subcover_image (c := O') hO'
    fun q hq => mem_biUnion hq (hpO q hq)
  have : Fintype t := ht.fintype
  obtain ⟨N, hN, hLN, hNU⟩ :=
    exists_compact_between hLC (isOpen_biUnion fun q hq => hO' q (htC hq)) hcover
  let O'' : Option t → Set E4 := fun o => o.elim Nᶜ fun q => O' q
  let G' : Option t → E4 → E4 := fun o => o.elim (fun x => x) fun q => G q
  have hO'' : ∀ o, IsOpen (O'' o) := by
    rintro (_ | q)
    · exact hN.isClosed.isOpen_compl
    · exact hO' q (htC q.2)
  have hcov : ∀ x, ∃ o, x ∈ O'' o := fun x => by
    by_cases hx : x ∈ N
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hNU hx)
      exact ⟨some ⟨q, hq⟩, hxq⟩
    · exact ⟨none, hx⟩
  have hG' : ∀ o, ContDiffOn ℝ ∞ (G' o) (O'' o) := by
    rintro (_ | q)
    · exact contDiffOn_id
    · exact hG q (htC q.2)
  obtain ⟨g, hg, hgw⟩ := Lasagna.exists_contDiff_glue hO'' hcov hG'
  have hfixO : ∀ x ∈ sphere (0 : E4) 1, ∀ o, x ∈ O'' o → G' o x = x := by
    rintro x hx (_ | q) hxo
    · rfl
    · exact hGfix q (htC q.2) x ⟨hxo, hx⟩
  have hgfix : ∀ x ∈ sphere (0 : E4) 1, g x = x := fun x hx => by
    obtain ⟨w, -, -, -, hw⟩ := hgw x
    exact (hw x (hfixO x hx)).1
  have hgpos : ∀ x ∈ sphere (0 : E4) 1, 0 < ⟪x, fderiv ℝ g x x⟫ := fun x hx => by
    obtain ⟨w, hw0, hwz, hw1, hw⟩ := hgw x
    rw [(hw x (hfixO x hx)).2 x, inner_sum]
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
    have hpos : ∀ o, x ∈ O'' o → 0 < ⟪x, fderiv ℝ (G' o) x x⟫ := by
      rintro (_ | q) hxo
      · simp [G', mem_sphere_zero_iff_norm.1 hx]
      · exact hGpos q (htC q.2) x ⟨hxo, hx⟩
    refine Finset.sum_pos' (fun o' _ => ?_) ⟨o, Finset.mem_univ o, ?_⟩
    · rw [real_inner_smul_right]
      by_cases h : x ∈ O'' o'
      · exact mul_nonneg (hw0 o') (hpos o' h).le
      · simp [hwz o' h]
    · rw [real_inner_smul_right]
      exact mul_pos ((hw0 o).lt_of_ne ho.symm) (hpos o (by_contra fun h => ho (hwz o h)))
  obtain ⟨Θ, hΘ, hΘS, hΘB, hev⟩ :=
    Lasagna.exists_supportedFamily_of_germ hg hgfix hgpos hO hSO
  obtain ⟨W₀, hW₀, hSW₀, hΘg⟩ := eventually_nhdsSet_iff_exists.1 hev
  refine ⟨Θ, hΘ, hΘS, hΘB, ?_⟩
  have hhat : ContinuousOn (fun y : E4 => ‖y‖⁻¹ • y) {0}ᶜ := fun y hy =>
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy)).smul
      continuousAt_id).continuousWithinAt
  have hhatp : ∀ {ρ : ℝ} {p : E4}, 0 < ρ → p ∈ L → ‖ρ • p‖⁻¹ • ρ • p = p := fun {ρ p} hρ hp => by
    rw [norm_smul, hL1 p hp, mul_one, Real.norm_of_nonneg hρ.le, smul_smul,
      inv_mul_cancel₀ hρ.ne', one_smul]
  let Ω : Set E4 := (W₀ ∩ interior N) ∩ ({0}ᶜ ∩ (fun y : E4 => ‖y‖⁻¹ • y) ⁻¹' U)
  have hΩ : IsOpen Ω := (hW₀.inter isOpen_interior).inter
    (hhat.isOpen_inter_preimage isOpen_compl_singleton hU)
  have hLΩ : L ⊆ Ω := fun p hp => by
    have hp1 := hL1 p hp
    refine ⟨⟨hSW₀ (mem_sphere_zero_iff_norm.2 hp1), hLN hp⟩, fun h => ?_, ?_⟩
    · rw [h, norm_zero] at hp1
      exact zero_ne_one hp1
    · show ‖p‖⁻¹ • p ∈ U
      rw [hp1, inv_one, one_smul]
      exact hLU hp
  have hΘval : ∀ x ∈ Ω ∩ range ι, ∃ p ∈ L, Θ 1 x = ‖x‖ • p := fun x hx => by
    obtain ⟨w, -, -, -, hw⟩ := hgw x
    refine ⟨_, hRL _ hx.1.2.2, ?_⟩
    rw [hΘg x hx.1.1.1]
    refine (hw _ ?_).1
    rintro (_ | q) hxo
    · exact absurd (interior_subset hx.1.1.2) hxo
    · exact hGval q (htC q.2) x ⟨hxo, hx.2⟩
  -- the surface does not return to the sphere away from the curves
  have hrest : ∀ x ∈ range ι \ Ω, Θ 1 x ∉ sphere (0 : E4) 1 := fun x hx hs => by
    have e : Θ 1 x = x := (hΘ.bijective 1).1 (hΘS 1 _ hs)
    rw [e] at hs
    exact hx.2 (hLΩ (hL.subset ⟨hx.1, hs⟩))
  have hfar : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1), y ∈ Θ 1 '' range ι → ∃ p ∈ L, y = ‖y‖ • p := by
    have hC : IsClosed (Θ 1 '' (range ι \ Ω)) :=
      ((isCompact_range hι.continuous).diff hΩ).image (hΘ.contDiff 1).continuous |>.isClosed
    filter_upwards [hC.isOpen_compl.mem_nhdsSet.2 fun y hy => by
      rintro ⟨x, hx, rfl⟩
      exact hrest x hx hy] with y hy
    rintro ⟨x, hx, rfl⟩
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨p, hp, e⟩ := hΘval x ⟨hxΩ, hx⟩
      refine ⟨p, hp, ?_⟩
      rw [e, norm_smul, hL1 p hp, mul_one, norm_norm]
    · exact absurd ⟨x, ⟨hx, hxΩ⟩, rfl⟩ hy
  -- it fills the cone near the sphere
  have hfill : ∀ᶠ ρ in 𝓝 (1 : ℝ), ∀ p ∈ L, p ∈ L → ρ • p ∈ Θ 1 '' range ι := by
    refine hLC.eventually_forall_of_forall_eventually fun p hp => ?_
    obtain ⟨i, t₀, rfl⟩ := mem_iUnion.1 hp
    set p := c i t₀ with hpdef
    obtain ⟨s, hs⟩ := (hL.symm.subset hp).1
    have hs1 : ‖ι s‖ = 1 := by rw [hs]; exact hL1 _ hp
    obtain ⟨g', a, O₀, hO₀, haO, hg', hga, hder', hgS, -⟩ :=
      exists_plane_chart hι hinj (hint s hs1)
    let γ : E2 → E4 := fun u => Θ 1 (g' u)
    let κ : ℝ × ℝ → E4 := fun b => b.1 • c i b.2
    have hκs : ContDiff ℝ ∞ κ := contDiff_fst.smul ((hc i).comp contDiff_snd)
    have hg'a : ContDiffAt ℝ ∞ g' a := hg'.contDiffAt (hO₀.mem_nhds haO)
    have hγs : ContDiffAt ℝ ∞ γ a := (hΘ.contDiff 1).contDiffAt.comp a hg'a
    have hγd : HasFDerivAt γ ((fderiv ℝ (Θ 1) (g' a)).comp (fderiv ℝ g' a)) a :=
      ((hΘ.contDiff 1).differentiable (by simp) (g' a)).hasFDerivAt.comp a
        (hg'a.differentiableAt (by simp)).hasFDerivAt
    have hγinj : Injective (fderiv ℝ γ a) := by
      rw [hγd.fderiv]
      refine (hΘ.bijective_fderiv 1 _).1.comp fun x y e => hd s ?_
      rw [← hder', ← hder']
      exact e
    have hdc : HasDerivAt (c i) (deriv (c i) t₀) t₀ :=
      ((hc i).differentiable (by simp) t₀).hasDerivAt
    have hperp : ⟪p, deriv (c i) t₀⟫ = 0 := by
      have h1 : (fun t => ‖c i t‖ ^ 2) = fun _ => (1 : ℝ) := funext fun t => by
        rw [hL1 _ (mem_iUnion.2 ⟨i, t, rfl⟩), one_pow]
      have h2 := hdc.norm_sq
      rw [h1] at h2
      have := h2.unique (hasDerivAt_const t₀ (1 : ℝ))
      simpa using this
    have hκinj : Injective (fderiv ℝ κ (1, t₀)) := by
      have hk : HasFDerivAt κ _ (1, t₀) := (hasFDerivAt_fst (p := ((1 : ℝ), t₀))).fun_smul
        (hdc.hasFDerivAt.comp ((1 : ℝ), t₀) hasFDerivAt_snd)
      rw [hk.fderiv, injective_iff_map_eq_zero]
      rintro ⟨u, v⟩ huv
      simp only [add_apply, one_smul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ← hpdef] at huv
      have h1 := congrArg (fun z => ⟪p, z⟫) huv
      simp [inner_add_right, real_inner_smul_right, hperp, hL1 _ hp] at h1
      rw [h1, zero_smul, add_zero, smul_eq_zero] at huv
      exact Prod.ext h1 (huv.resolve_right (hne i t₀))
    have h0 : γ a = κ (1, t₀) := by
      show Θ 1 (g' a) = (1 : ℝ) • c i t₀
      rw [one_smul, hga, hs]
      exact hΘS 1 _ (mem_sphere_zero_iff_norm.2 (hL1 _ hp))
    have hfac : ∀ B ∈ 𝓝 ((1 : ℝ), t₀), ∀ᶠ u in 𝓝 a, γ u ∈ κ '' B := by
      intro B hB
      obtain ⟨B₁, hB₁, B₂, hB₂, hBB⟩ := mem_nhds_prod_iff.1 hB
      have hcont := hg'a.continuousAt
      have hgp : g' a = p := hga.trans hs
      have hnorm : Tendsto (fun u => ‖g' u‖) (𝓝 a) (𝓝 1) := by
        have := hcont.norm.tendsto
        rwa [hgp, hL1 _ hp] at this
      have hdir : Tendsto (fun u => ‖γ u‖⁻¹ • γ u) (𝓝 a) (𝓝 p) := by
        have h := ((hγs.continuousAt.norm.inv₀ (?_ : ‖γ a‖ ≠ 0)).smul hγs.continuousAt).tendsto
        · simp only [Pi.smul_apply', Pi.inv_apply] at h
          rwa [show ‖γ a‖⁻¹ • γ a = p by rw [h0]; simp [κ, hL1 _ hp, ← hpdef]] at h
        · rw [h0]; simp [κ, hL1 _ hp, ← hpdef]
      filter_upwards [hcont.preimage_mem_nhds (hΩ.mem_nhds (hgp.symm ▸ hLΩ hp)),
        hO₀.mem_nhds haO, hnorm.eventually hB₁,
        hdir.eventually (eventually_parameter_near (fun j => (hc j).continuous) hper hcinj i t₀
          hB₂)] with u hu huO hu1 hu2
      obtain ⟨p', hp', e⟩ := hΘval (g' u) ⟨hu, hgS u⟩
      have hpos : 0 < ‖g' u‖ := norm_pos_iff.2 hu.2.1
      have hp'' : ‖γ u‖⁻¹ • γ u = p' := by simp only [γ, e]; exact hhatp hpos hp'
      obtain ⟨t', ht', he'⟩ := hu2 (hp''.symm ▸ hp')
      refine ⟨(‖g' u‖, t'), hBB ⟨hu1, ht'⟩, ?_⟩
      show ‖g' u‖ • c i t' = γ u
      rw [he', hp'']
      exact e.symm
    have hmem := Lasagna.eventually_mem_range_of_factor (by simp : finrank ℝ E2 = finrank ℝ (ℝ × ℝ))
      (hκs.contDiffAt.hasStrictFDerivAt (by simp)) hκinj
      (hγs.hasStrictFDerivAt (by simp)) hγinj h0 hfac
    obtain ⟨B₁, hB₁, B₂, hB₂, hBB⟩ := mem_nhds_prod_iff.1 hmem
    have hsub : range γ ⊆ Θ 1 '' range ι := range_subset_iff.2 fun u => by
      exact ⟨g' u, hgS u, rfl⟩
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hB₁ (eventually_parameter_near (fun j => (hc j).continuous)
      hper hcinj i t₀ hB₂)] with z hz hzL
    obtain ⟨t', ht', e⟩ := hz.2 hzL
    have h := hsub (hBB (show (z.1, t') ∈ B₁ ×ˢ B₂ from ⟨hz.1, ht'⟩))
    simpa [κ, e] using h
  obtain ⟨δ, hδ, hfarδ⟩ :=
    (isCompact_sphere (0 : E4) 1).exists_cthickening_subset_open
      (isOpen_interior) (subset_interior_iff_mem_nhdsSet.2 hfar)
  obtain ⟨ε, hε, hεfill⟩ := Metric.eventually_nhds_iff.1 hfill
  refine ⟨min δ (min ε (1 / 2)), ⟨lt_min hδ (lt_min hε one_half_pos),
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt one_half_lt_one)⟩, fun x hx => ?_⟩
  have hxδ : |‖x‖ - 1| < δ := hx.trans_le (min_le_left _ _)
  have hxε : |‖x‖ - 1| < ε := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxh : |‖x‖ - 1| < 1 / 2 := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpos : 0 < ‖x‖ := by linarith [(abs_lt.1 hxh).1]
  have hmem : x ∈ cthickening δ (sphere (0 : E4) 1) := by
    refine mem_cthickening_of_dist_le x (‖x‖⁻¹ • x) δ _
      (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (norm_pos_iff.1 hpos))) ?_
    rw [dist_eq_norm]
    have : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    refine le_of_eq_of_le ?_ hxδ.le
    calc |1 - ‖x‖⁻¹| * ‖x‖ = |(1 - ‖x‖⁻¹) * ‖x‖| := by rw [abs_mul, abs_norm]
      _ = |‖x‖ - 1| := by congr 1; field_simp
  constructor
  · intro h
    obtain ⟨p, hp, e⟩ := interior_subset (hfarδ hmem) h
    rw [e, hhatp hpos hp]
    exact hp
  · intro h
    have := hεfill (y := ‖x‖) (by rwa [Real.dist_eq]) _ h h
    rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

end FloerLinks.LinkedBall

end
