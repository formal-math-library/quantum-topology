/-
Charts of a trisection adapted to maps of the models.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.LocallyTrisected
import Canon.Lemmas.HandleCalculus.AdaptedBall.Moves
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.HandleCalculus.Corner.SoftShrink
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.OpenedPiece
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.SectorTube
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Standard
import Canon.Lemmas.HandleCalculus.Trisection.Rigidity

/-!
# Adapted charts

Near a point of the surface one trisection chart is at once the closing of half charts of the
models of the three pieces and the restriction to the three rays of half charts of the models of
the three faces, for suitable maps of the models.

## Main definitions

* `HandleCalculus.rayMap c`: three-space as the product of the plane with the line of the ray `c`.
* `HandleCalculus.IsPieceFaceMap`: the clause of a trisection for the map of a face.
* `HandleCalculus.IsSumChart`: the chart with half charts in all six models.

## Main results

* `HandleCalculus.IsTrisection.exists_adapted`: positive adapted charts exist.
-/

open Set Function Filter Metric Manifold Module Topology Trisection
open scoped Manifold ContDiff Topology RealInnerProductSpace Real

noncomputable section

namespace HandleCalculus

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section HalfChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ℓ : E →L[ℝ] ℝ} {D : Set E} {a s : E → E}

omit [FiniteDimensional ℝ E] in
/-- An injective local diffeomorphism which carries exactly a half space into the domain is a
half chart. -/
theorem isHalfChart_of_isLocalDiffeomorph (hl : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a)
    (hi : Injective a) (hm : ∀ x, a x ∈ D ↔ 0 ≤ ℓ x) : IsHalfChart ℓ D a :=
  ⟨hl.contMDiff.contDiff, hi, fun x => by
    rw [← mfderiv_eq_fderiv]
    exact ((hl x).mfderivToContinuousLinearEquiv (by simp)).bijective, hm⟩

/-- A half chart after a change of variables which keeps the half space is a half chart. -/
theorem IsHalfChart.comp_local (ha : IsHalfChart ℓ D a)
    (hs : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s) (hsi : Injective s)
    (hsl : ∀ x, 0 ≤ ℓ (s x) ↔ 0 ≤ ℓ x) : IsHalfChart ℓ D (a ∘ s) :=
  isHalfChart_of_isLocalDiffeomorph
    (fun x => IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) E (hs x) (ha.isLocalDiffeomorph _))
    (ha.injective.comp hsi) fun x => (ha.mem_iff _).trans (hsl x)

end HalfChart

/-- The inner product with a coordinate axis is the coordinate. -/
theorem inner_single_one {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
  simp [EuclideanSpace.inner_single_left]

/-- A chart followed after a radial shrinking is a chart. -/
theorem IsTrisectionChart.comp_softShrink {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {T : Fin 3 → Set M}
    {φ : EuclideanSpace ℝ (Fin 4) → M} (hφ : IsTrisectionChart T φ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsTrisectionChart T (φ ∘ softShrink ρ) := by
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (φ ∘ softShrink ρ) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 4) M (isLocalDiffeomorph_softShrink hρ x) (hφ.2.1 _)
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hl.isLocalHomeomorph.continuous
    (hφ.1.injective.comp (softShrink_injective hρ)) hl.isLocalHomeomorph.isOpenMap, hl,
    fun c => Set.ext fun x => ?_⟩
  refine (Set.ext_iff.1 (hφ.2.2 c) _).trans ?_
  exact smul_mem_sectorBlock_iff (softFactor_pos hρ x)

/-- The shrinking commutes with maps that are homogeneous and keep the length. -/
theorem softShrink_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : E → F} (hn : ∀ x, ‖L x‖ = ‖x‖)
    (hs : ∀ (t : ℝ) (x : E), 0 ≤ t → L (t • x) = t • L x) {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    L (softShrink ρ x) = softShrink ρ (L x) := by
  rw [softShrink, hs _ _ (softFactor_pos hρ x).le, softShrink, softFactor, softFactor, hn]

/-- Every point of a sector block is a value of the closing on the half space. -/
theorem exists_cornerMap_eq {c : Fin 3} {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ sectorBlock c) :
    ∃ x, 0 ≤ x 3 ∧ cornerMap c x = v := by
  obtain ⟨r, θ, hr, h1, h2, hp⟩ := hv
  have e0 : v 2 = r * Real.cos θ := by
    simpa [Trisection.polar] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hp
  have e1 : v 3 = r * Real.sin θ := by
    simpa [Trisection.polar] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hp
  set a := (θ - 2 * π * (c : ℝ) / 3) * 3 / 2 with ha
  have ha' : a ∈ Ioc (-π) π ∧ 0 ≤ a := by
    have := Real.pi_pos
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [ha] <;> linarith [show 2 * π * ((c : ℝ) + 1) / 3 =
      2 * π * (c : ℝ) / 3 + 2 * π / 3 by ring]
  refine ⟨!₂[v 0, v 1, r * Real.cos a, r * Real.sin a], ?_, ?_⟩
  · simpa using mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ha'.2 ha'.1.2)
  set z : ℂ := ⟨r * Real.cos a, r * Real.sin a⟩
  have hz : z = (r : ℂ) * (Complex.cos a + Complex.sin a * Complex.I) :=
    Complex.ext (by simp [z, Complex.cos_ofReal_re, Complex.sin_ofReal_re])
      (by simp [z, Complex.cos_ofReal_re, Complex.sin_ofReal_re])
  have hn : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr]
  have hang : r ≠ 0 → 2 * π * (c : ℝ) / 3 + 2 * z.arg / 3 = θ := fun h => by
    rw [hz, Complex.arg_mul_cos_add_sin_mul_I (lt_of_le_of_ne hr (Ne.symm h)) ha'.1, ha]
    ring
  rcases eq_or_ne r 0 with rfl | h
  · have hz0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    ext i
    fin_cases i <;> simp [cornerMap, e0, e1, hz0]
  · ext i
    fin_cases i <;> simp [cornerMap, e0, e1, hn, hang h, z]

/-- Three-space in four-space, the last axis going to the ray `c` of the plane of the sectors. -/
def rayMap (c : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 0, y 1, y 2 * Real.cos (2 * π * (c : ℝ) / 3),
        y 2 * Real.sin (2 * π * (c : ℝ) / 3)]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun t a => by ext i; fin_cases i <;> simp <;> ring }

theorem rayMap_apply (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    rayMap c y = !₂[y 0, y 1, y 2 * Real.cos (2 * π * (c : ℝ) / 3),
      y 2 * Real.sin (2 * π * (c : ℝ) / 3)] := rfl

theorem norm_rayMap (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) : ‖rayMap c y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_three]
  simp [rayMap_apply]
  linear_combination y 2 ^ 2 * Real.sin_sq_add_cos_sq (2 * π * (c : ℝ) / 3)

theorem rayMap_injective (c : Fin 3) : Injective (rayMap c) :=
  (injective_iff_map_eq_zero _).2 fun y hy => by
    rw [← norm_eq_zero, norm_rayMap] at *
    simpa using hy

/-- The two blocks at the ray `c` meet in the image of the half space under `rayMap c`. -/
theorem mem_rayBlock_iff (c : Fin 3) (v : EuclideanSpace ℝ (Fin 4)) :
    v ∈ sectorBlock (c + 2) ∧ v ∈ sectorBlock c ↔ ∃ y, 0 ≤ y 2 ∧ rayMap c y = v := by
  refine (SphereTrisection.mem_ray_iff c _).trans ⟨?_, ?_⟩
  · rintro ⟨r, hr, he⟩
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) he
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) he
    simp [Trisection.polar, SphereTrisection.startAngle] at e0 e1
    refine ⟨!₂[v 0, v 1, r], by simpa using hr, ?_⟩
    ext i
    fin_cases i <;> simp [rayMap_apply, e0, e1]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y 2, hy, by
      ext i
      fin_cases i <;> simp [rayMap_apply, Trisection.polar, SphereTrisection.startAngle]⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- The clause of a trisection for a map of a face. -/
structure IsPieceFaceMap (g : ℕ) (T : Fin 3 → Set M) (c : Fin 3)
    (h : EuclideanSpace ℝ (Fin 3) → M) (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The map is defined on an open set. -/
  isOpen : IsOpen U
  /-- The set contains the model. -/
  subset : Manifold3.smoothHandlebody g ⊆ U
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 4) ∞ h U
  /-- It is an immersion on the model. -/
  injective_mfderiv :
    ∀ x ∈ Manifold3.smoothHandlebody g, Injective (mfderiv (𝓡 3) (𝓡 4) h x)
  /-- It is injective on the model. -/
  injOn : InjOn h (Manifold3.smoothHandlebody g)
  /-- It covers the face. -/
  image_eq : h '' Manifold3.smoothHandlebody g = T (c + 2) ∩ T c
  /-- The boundary goes to the surface. -/
  image_frontier : h '' frontier (Manifold3.smoothHandlebody g) = ⋂ c', T c'

omit [T2Space M] in
/-- Near a point of the boundary the interior of the model of a face is dense. -/
theorem mem_closure_interior_smoothHandlebody {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ frontier (Manifold3.smoothHandlebody g)) :
    q ∈ closure (interior (Manifold3.smoothHandlebody g)) := by
  obtain ⟨R, -, hR, -, -⟩ := exists_capSum_smoothHandlebody g 0
  obtain ⟨b, hb, rfl⟩ := hR.exists_chart q hq
  set e : E3 := EuclideanSpace.single 2 1
  have hℓ : innerSL ℝ e e = 1 := by simp [e, innerSL_apply_apply]
  have ht : Tendsto (fun t : ℝ => b (t • e)) (𝓝[>] 0) (𝓝 (b 0)) :=
    ((hb.isLocalDiffeomorph.contMDiff.continuous.comp
      (continuous_id.smul continuous_const)).tendsto' 0 (b 0) (by simp)).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
  have h0 : innerSL ℝ e (t • e) = t := by rw [map_smul, hℓ, smul_eq_mul, mul_one]
  by_contra hint
  have hfr : b (t • e) ∈ frontier (Manifold3.smoothHandlebody g) :=
    ⟨subset_closure ((hb.mem_iff _).2 (h0.symm ▸ ht.le)), hint⟩
  rw [hb.mem_frontier_iff hℓ, h0] at hfr
  exact ht.ne' hfr

omit [T2Space M] in
/-- A linear map which is injective after a map of maximal rank gives a bijection. -/
private theorem bijective_comp_of_kernel {A : E3 →L[ℝ] E4} {P : E4 →L[ℝ] E3} {L : E3 →L[ℝ] E4}
    (hA : Injective A) (h : ∀ w, L (P (A w)) = A w) : Bijective (P.comp A) := by
  have hi : Injective (P.comp A : E3 →L[ℝ] E3) := (injective_iff_map_eq_zero _).2 fun w hw => by
    refine hA ?_
    rw [← h w, map_zero, show P (A w) = 0 from hw, map_zero]
  exact ⟨hi, (P.comp A).toLinearMap.injective_iff_surjective.1 hi⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- **The half chart of a face.**  In a trisection chart the model of a face has half charts
which become the ray, for all small radii. -/
theorem IsPieceFaceMap.eventually_exists_halfChart {c : Fin 3} {h : EuclideanSpace ℝ (Fin 3) → M}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hh : IsPieceFaceMap g T c h U)
    {φ : EuclideanSpace ℝ (Fin 4) → M} (hφ : IsTrisectionChart T φ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ a,
      IsHalfChart (innerSL ℝ (EuclideanSpace.single 2 1)) (Manifold3.smoothHandlebody g) a ∧
        ∀ x, 0 ≤ x 2 → h (a x) = φ (softShrink ρ (rayMap c x)) := by
  set S := Manifold3.smoothHandlebody g
  have hSc : IsCompact S := Manifold3.isCompact_smoothHandlebody g
  have hS0 : φ 0 ∈ ⋂ c', T c' := hφ.mem_iInter
  obtain ⟨q, hq, hhq⟩ := hh.image_frontier.ge hS0
  have hqS : q ∈ S := hSc.isClosed.frontier_subset hq
  set χ := invFunOn φ univ with hχ
  have hχφ : ∀ z, χ (φ z) = z := fun z => hφ.injective.injOn.leftInvOn_invFunOn (mem_univ z)
  set W := U ∩ h ⁻¹' range φ with hW
  have hWo : IsOpen W :=
    hh.contMDiffOn.continuousOn.isOpen_inter_preimage hh.isOpen hφ.1.isOpen_range
  have hqW : q ∈ W := ⟨hh.subset hqS, 0, hhq.symm⟩
  have hχl : ∀ z, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ χ (φ z) := fun z =>
    isLocalDiffeomorphAt_invFunOn isOpen_univ hφ.injective.injOn (mem_univ z) (hφ.2.1 z)
  have hd : ∀ v ∈ W, ContMDiffAt (𝓡 3) (𝓡 4) ∞ (χ ∘ h) v := fun v hv => by
    obtain ⟨z, hz⟩ := hv.2
    exact (hz ▸ (hχl z).contMDiffAt).comp v
      ((hh.contMDiffOn v hv.1).contMDiffAt (hh.isOpen.mem_nhds hv.1))
  have hdC : ContDiffOn ℝ ∞ (χ ∘ h) W := fun v hv =>
    (contMDiffAt_iff_contDiffAt.1 (hd v hv)).contDiffWithinAt
  let P : E4 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, x 2 * Real.cos (2 * π * (c : ℝ) / 3) +
        x 3 * Real.sin (2 * π * (c : ℝ) / 3)]
      map_add' := fun a b => by
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := fun t a => by
        ext i
        fin_cases i <;> simp
        ring }
  have hP : ∀ y, P (rayMap c y) = y := fun y => by
    ext i
    fin_cases i <;> simp [P, rayMap_apply]
    linear_combination y 2 * Real.sin_sq_add_cos_sq (2 * π * (c : ℝ) / 3)
  have hmem : ∀ v ∈ S ∩ W, ∃ y, 0 ≤ y 2 ∧ rayMap c y = χ (h v) ∧ φ (χ (h v)) = h v := by
    rintro v ⟨hv, hvW⟩
    obtain ⟨z, hz⟩ := hvW.2
    have hT : h v ∈ T (c + 2) ∩ T c := hh.image_eq ▸ mem_image_of_mem h hv
    rw [← hz] at hT
    obtain ⟨y, hy, e⟩ := (mem_rayBlock_iff c z).1 ⟨(Set.ext_iff.1 (hφ.2.2 _) z).1 hT.1,
      (Set.ext_iff.1 (hφ.2.2 _) z).1 hT.2⟩
    exact ⟨y, hy, by rw [← hz, hχφ, e], by rw [← hz, hχφ]⟩
  set N : E4 →L[ℝ] E4 := ContinuousLinearMap.id ℝ E4 - (rayMap c).comp P with hN
  have hNint : ∀ v ∈ interior S ∩ W, N.comp (fderiv ℝ (χ ∘ h) v) = 0 := fun v hv => by
    have hev : (N ∘ (χ ∘ h)) =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [(isOpen_interior.inter hWo).mem_nhds hv] with w hw
      obtain ⟨y, -, e, -⟩ := hmem w ⟨interior_subset hw.1, hw.2⟩
      simp [hN, ← e, hP]
    have hdiff : DifferentiableAt ℝ (χ ∘ h) v :=
      (hdC.differentiableOn (by simp) v hv.2).differentiableAt (hWo.mem_nhds hv.2)
    rw [← (N.hasFDerivAt.comp v hdiff.hasFDerivAt).fderiv, hev.fderiv_eq]
    exact fderiv_const_apply 0
  have hNq : N.comp (fderiv ℝ (χ ∘ h) q) = 0 := by
    have hc : ContinuousOn (fun v => N.comp (fderiv ℝ (χ ∘ h) v)) W :=
      (ContinuousLinearMap.compL ℝ E3 E4 E4 N).continuous.comp_continuousOn
        (hdC.continuousOn_fderiv_of_isOpen hWo (by simp))
    have hcl : q ∈ closure (interior S ∩ W) := by
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨w, hwV, hw⟩ := mem_closure_iff_nhds.1 (mem_closure_interior_smoothHandlebody hq)
        _ (inter_mem hV (hWo.mem_nhds hqW))
      exact ⟨w, hwV.1, hw, hwV.2⟩
    exact (hc.continuousAt (hWo.mem_nhds hqW)).continuousWithinAt.eq_const_of_mem_closure
      hcl hNint
  have hinj : Injective (fderiv ℝ (χ ∘ h) q) := by
    have hhd : MDifferentiableAt (𝓡 3) (𝓡 4) h q :=
      ((hh.contMDiffOn q hqW.1).contMDiffAt (hh.isOpen.mem_nhds hqW.1)).mdifferentiableAt
        (by simp)
    have hχd : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ χ (h q) := hhq ▸ hχl 0
    rw [← mfderiv_eq_fderiv, mfderiv_comp q (hχd.mdifferentiableAt (by simp)) hhd]
    exact ((hχd.mfderivToContinuousLinearEquiv (by simp)).injective).comp
      (hh.injective_mfderiv q hqS)
  set k' : E3 → E3 := P ∘ (χ ∘ h) with hk'
  have hk'q : k' q = 0 := by simp [hk', hhq, hχφ]
  have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k' q := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hWo.mem_nhds hqW) fun v hv =>
        P.contDiff.contMDiff.contMDiffAt.comp v (hd v hv)) ?_
    have hdiff : DifferentiableAt ℝ (χ ∘ h) q :=
      (hdC.differentiableOn (by simp) q hqW).differentiableAt (hWo.mem_nhds hqW)
    rw [mfderiv_eq_fderiv, hk', (P.hasFDerivAt.comp q hdiff.hasFDerivAt).fderiv]
    refine bijective_comp_of_kernel (L := rayMap c) hinj fun w => ?_
    have := congrArg (fun L : E3 →L[ℝ] E4 => L w) hNq
    simp [hN, sub_eq_zero] at this
    exact this.symm
  obtain ⟨Ψ, hqΨ, hΨ⟩ := hloc
  set V := Ψ.source ∩ W with hV
  have hVo : IsOpen V := Ψ.open_source.inter hWo
  have himg : IsOpen (Ψ '' V) :=
    Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hVo inter_subset_left
  set K := h '' (S \ V) with hK
  have hKc : IsClosed K := ((hSc.diff hVo).image_of_continuousOn
    (hh.contMDiffOn.continuousOn.mono (sdiff_subset.trans hh.subset))).isClosed
  have h0K : φ 0 ∉ K := by
    rintro ⟨v, ⟨hv, hvV⟩, e⟩
    exact hvV (hh.injOn hv hqS (e.trans hhq.symm) ▸ ⟨hqΨ, hqW⟩)
  have hO : Ψ '' V ∩ (fun z => φ (rayMap c z)) ⁻¹' Kᶜ ∈ 𝓝 (0 : E3) := by
    refine (himg.inter (hKc.isOpen_compl.preimage
      (hφ.1.continuous.comp (rayMap c).continuous))).mem_nhds ⟨?_, ?_⟩
    · exact ⟨q, ⟨hqΨ, hqW⟩, (hΨ hqΨ).symm.trans hk'q⟩
    · simpa using h0K
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
  have hin : ∀ x : E3, softShrink ρ x ∈ Ψ '' V ∧ φ (rayMap c (softShrink ρ x)) ∉ K := fun x =>
    hball (mem_ball_zero_iff.2 ((norm_softShrink_lt hρ.1 x).trans hρ.2))
  set a : E3 → E3 := fun x => Ψ.symm (softShrink ρ x) with ha
  have hVa : ∀ x, a x ∈ V ∧ k' (a x) = softShrink ρ x := fun x => by
    obtain ⟨v, hv, e⟩ := (hin x).1
    have hav : a x = v := by rw [ha]; simp only; rw [← e]; exact Ψ.left_inv hv.1
    rw [hav, hΨ hv.1, e]
    exact ⟨hv, rfl⟩
  have hback : ∀ x, 0 ≤ x 2 → a x ∈ S ∧ h (a x) = φ (softShrink ρ (rayMap c x)) := fun x hx => by
    have hy : 0 ≤ softShrink ρ x 2 := by
      rw [softShrink, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (softFactor_pos hρ.1 x).le hx
    have hbl := (mem_rayBlock_iff c (rayMap c (softShrink ρ x))).2 ⟨_, hy, rfl⟩
    obtain ⟨v, hv, e⟩ := hh.image_eq.ge
      (show φ (rayMap c (softShrink ρ x)) ∈ T (c + 2) ∩ T c from
        ⟨(Set.ext_iff.1 (hφ.2.2 _) _).2 hbl.1, (Set.ext_iff.1 (hφ.2.2 _) _).2 hbl.2⟩)
    have hvV : v ∈ V := by_contra fun hvV => (hin x).2 ⟨v, ⟨hv, hvV⟩, e⟩
    have hva : v = a x := by
      refine Ψ.toPartialEquiv.injOn hvV.1 (hVa x).1.1 ((hΨ hvV.1).symm.trans ?_)
      rw [← hΨ (hVa x).1.1, (hVa x).2]
      show P (χ (h v)) = _
      rw [e, hχφ, hP]
    rw [← hva, e, softShrink_map (norm_rayMap c) (fun t y _ => map_smul _ t y) hρ.1]
    exact ⟨hv, rfl⟩
  refine ⟨a, isHalfChart_of_isLocalDiffeomorph (fun x => ?_) (fun x x' e => ?_) fun x => ?_,
    fun x hx => (hback x hx).2⟩
  · exact IsLocalDiffeomorphAt.comp (f := softShrink ρ) (g := Ψ.symm) (𝓡 3) E3
      (isLocalDiffeomorph_softShrink hρ.1 x)
      ⟨Ψ.symm, by
        obtain ⟨v, hv, e⟩ := (hin x).1
        exact e ▸ Ψ.map_source hv.1, fun _ _ => rfl⟩
  · exact softShrink_injective hρ.1 (by rw [← (hVa x).2, e, (hVa x').2])
  · rw [innerSL_apply_apply, inner_single_one]
    refine ⟨fun hx => ?_, fun hx => (hback x hx).1⟩
    obtain ⟨y, hy, e, -⟩ := hmem _ ⟨hx, (hVa x).1.2⟩
    have h2 : softShrink ρ x = y := by
      rw [← (hVa x).2, hk', comp_apply, comp_apply, ← e, hP]
    rw [← h2, softShrink, PiLp.smul_apply, smul_eq_mul] at hy
    exact nonneg_of_mul_nonneg_right hy (softFactor_pos hρ.1 x)

/-- A chart is adapted to a trisection: it is the closing of half charts of the three models of
pieces and the ray of half charts of the three models of faces, for suitable maps. -/
structure IsSumChart (g : ℕ) (k : Fin 3 → ℕ) (T : Fin 3 → Set M)
    (φ : EuclideanSpace ℝ (Fin 4) → M) : Prop where
  /-- It is a chart of the three sets. -/
  isTrisectionChart : IsTrisectionChart T φ
  /-- The half charts of the pieces. -/
  exists_piece : ∀ c, ∃ f a, IsPieceMap T c (k c) f ∧
    IsHalfChart (innerSL ℝ (EuclideanSpace.single 3 1)) (Trisection.model (k c)) a ∧
      ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x)
  /-- The half charts of the faces. -/
  exists_face : ∀ c, ∃ h U a, IsPieceFaceMap g T c h U ∧
    IsHalfChart (innerSL ℝ (EuclideanSpace.single 2 1)) (Manifold3.smoothHandlebody g) a ∧
      ∀ x, 0 ≤ x 2 → h (a x) = φ (rayMap c x)

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- An adapted chart may be reflected. -/
theorem IsSumChart.comp_reflect {φ : EuclideanSpace ℝ (Fin 4) → M}
    (hφ : IsSumChart g k T φ) : IsSumChart g k T (φ ∘ reflect) where
  isTrisectionChart := hφ.isTrisectionChart.comp_reflect
  exists_piece c := by
    obtain ⟨f, a, hf, ha, he⟩ := hφ.exists_piece c
    have h3 : ∀ x, reflect x 3 = x 3 := fun x => by simp [reflect_apply]
    refine ⟨f, a ∘ reflect, hf, ha.comp_local
      reflect.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph reflect.injective
      (fun x => by simp only [innerSL_apply_apply, inner_single_one, h3]), fun x hx => ?_⟩
    rw [comp_apply, comp_apply, he _ (by rwa [h3])]
    congr 1
    ext i
    fin_cases i <;> simp [cornerMap, reflect_apply]
  exists_face c := by
    obtain ⟨h, U, a, hh, ha, he⟩ := hφ.exists_face c
    set R : E3 ≃ₗᵢ[ℝ] E3 := equatorReflection (EuclideanSpace.single 0 1)
    have hR : ∀ x, R x = x - (2 * x 0) • EuclideanSpace.single 0 1 := fun x => by
      rw [equatorReflection_apply (by simp), inner_single_one]
    have h2 : ∀ x, R x 2 = x 2 := fun x => by simp [hR]
    refine ⟨h, U, a ∘ R, hh, ha.comp_local
      R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph R.injective
      (fun x => by simp only [innerSL_apply_apply, inner_single_one, h2]), fun x hx => ?_⟩
    rw [comp_apply, comp_apply, he _ (by rwa [h2])]
    congr 1
    ext i
    fin_cases i <;> simp [rayMap_apply, reflect_apply, hR]

/-- **Adapted charts.**  A trisection has an adapted chart which is positive for given
orientations. -/
theorem IsTrisection.exists_adapted (hT : IsTrisection g k T)
    (o : Manifold.Orientation (𝓡 4) M) (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    ∃ φ, IsSumChart g k T φ ∧ (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ := by
  have := hT.compactSpace
  obtain ⟨S, _, _, _, _, _, _, _, Φ, hΦ⟩ :=
    hT.isLocallyTrisected.exists_sectorTube (isClosed_iInter hT.isClosed_piece)
  have hpm : ∀ c, ∃ f, IsPieceMap T c (k c) f := fun c => by
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := hT.piece c
    exact ⟨f, h1, h2, h3, h4, h5⟩
  choose f₀ hf₀ using hpm
  choose gm hg hgi hgD using fun c => hΦ.exists_openedPiece_map (hf₀ c)
  choose U hUo hUk hUi hgU hUg using fun c =>
    exists_isOpen_injOn_superset (Model.isCompact_model (k c)) (hg c) (hgi c)
  obtain ⟨y⟩ : Nonempty S := inferInstance
  have hy : ∀ c, Φ (y, 0) ∈ gm c '' U c := fun c => by
    refine image_mono (hUk c) ?_
    rw [hgD c, mem_openedPiece_iff hΦ.preimage_eq hΦ.isOpenEmbedding.injective c
      (by simp)]
    simp
  obtain ⟨σ, hσ, hσ₁, hφ₁, hmem⟩ :=
    hΦ.exists_chart y (isOpen_iInter_of_finite hgU) (mem_iInter.2 hy)
  set φ₁ := Φ ∘ tubePoint y σ with hφ₁'
  choose b hbe hbl hb0 hbU hbk hbc using fun c =>
    hΦ.exists_lift c (hgD c) (hUo c) (hUk c) (hUi c) (hUg c) hσ hσ₁ hφ₁
      fun x => mem_iInter.1 (hmem x) c
  have hfm : ∀ c, IsPieceMap T c (k c) (tubeBend Φ (sectorFamily c) ∘ gm c) := fun c => by
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      hΦ.piece_map_spec c (Model.isCompact_model (k c)) (hg c) (hgi c) (hgD c)
    exact ⟨h1, h2, h3, h4, h5⟩
  have hin : ∀ c, ∃ h U, IsPieceFaceMap g T c h U := fun c => by
    obtain ⟨h, U, h1, h2, h3, h4, h5, h6, h7⟩ := hT.inter c
    exact ⟨h, U, h1, h2, h3, h4, h5, h6, h7⟩
  choose hm Um hhm using hin
  obtain ⟨ρ, hρa, hρ⟩ :=
    ((eventually_all.2 fun c => (hhm c).eventually_exists_halfChart hφ₁).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  choose a₃ ha₃ ha₃e using hρa
  have hρ' : 0 < ρ := hρ
  have hφ : IsSumChart g k T (φ₁ ∘ softShrink ρ) := by
    refine ⟨hφ₁.comp_softShrink hρ', fun c => ⟨_, b c ∘ softShrink ρ, hfm c, ?_, fun x hx => ?_⟩,
      fun c => ⟨hm c, Um c, a₃ c, hhm c, ha₃ c, ha₃e c⟩⟩
    · refine isHalfChart_of_isLocalDiffeomorph (fun x => IsLocalDiffeomorphAt.comp (𝓡 4) E4
        (isLocalDiffeomorph_softShrink hρ' x) (hbl c _))
        ((hbe c).injective.comp (softShrink_injective hρ')) fun x => ?_
      rw [comp_apply, ← mem_preimage, hbk c, mem_ofPred_eq, innerSL_apply_apply, inner_single_one,
        softShrink, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg_iff_of_pos_left (softFactor_pos hρ' x)
    · have hx' : 0 ≤ softShrink ρ x 3 := by
        rw [softShrink, PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg (softFactor_pos hρ' x).le hx
      show tubeBend Φ (sectorFamily c) (gm c (b c (softShrink ρ x))) = _
      rw [hbc c _ hx', comp_apply, hφ₁', comp_apply,
        softShrink_map (norm_cornerMap c) (fun t z ht => cornerMap_smul ht z) hρ']
  obtain ⟨oE', h⟩ :=
    Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hφ.isTrisectionChart.2.1 o
  rcases _root_.Orientation.eq_or_eq_neg oE oE' (Fintype.card_fin _) with e | e
  · exact ⟨_, hφ, e ▸ h⟩
  · exact ⟨_, hφ.comp_reflect, e ▸ preserves_comp_reflect hφ.isTrisectionChart.2.1 h⟩

end HandleCalculus

end
