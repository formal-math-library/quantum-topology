/-
Attaching 2-handles along two families of half tubes with the same bands gives the same manifold.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.AttachmentMap
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfTubeMatch
import Canon.Lemmas.Topology.FinitePieces

/-!
# Uniqueness of 2-handles

The 2-handles attached to a 4-manifold along a family of half tubes depend only on the bands of the
half tubes, that is on the attaching circles and their framings: another family with the same bands
is up to reflections the same near the cores, after a diffeomorphism of the 4-manifold with support
near the bands, and a reflection of a half tube extends over the handle.

## Main results

* `FurtherNotions.RelativeHandlebody.IsHalfTubeFamily.exists_diffeomorph`: two families of half tubes
  with the same bands.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.exists_diffeomorph_of_bands`: the 4-manifolds
  with the handles are diffeomorphic.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace HalfTube

/-! ### Diffeomorphisms with disjoint supports -/

/-- Diffeomorphisms with disjoint supports have a common composite. -/
theorem exists_diffeomorph_of_pairwise_disjoint {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace 4) B] [IsManifold (𝓡∂ 4) 1 B] {ι : Type*} [Finite ι]
    {U : ι → Set B} (hU : Pairwise (Disjoint on U)) {Ψ : ι → B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ B}
    (ho : ∀ i, ∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o (Ψ i))
    (hid : ∀ i, ∀ x ∉ U i, Ψ i x = x) :
    ∃ Φ : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ B, (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Φ) ∧
      (∀ x, (∀ i, x ∉ U i) → Φ x = x) ∧ ∀ i, ∀ x ∈ U i, Φ x = Ψ i x := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ Φ : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ B,
      (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Φ) ∧
      (∀ x, (∀ i ∈ s, x ∉ U i) → Φ x = x) ∧ ∀ i ∈ s, ∀ x ∈ U i, Φ x = Ψ i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl _ _ _, fun o => o.preserves_diffeomorph_refl,
        fun _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a s ha ih =>
      obtain ⟨Φ, h1, h2, h3⟩ := ih
      refine ⟨Φ.trans (Ψ a), fun o => (h1 o).diffeomorph_trans (ho a o), fun x hx => ?_,
        fun i hi x hx => ?_⟩
      · show Ψ a (Φ x) = x
        rw [h2 x fun i hi => hx i (Finset.mem_insert_of_mem hi),
          hid a x (hx a (Finset.mem_insert_self a s))]
      · show Ψ a (Φ x) = Ψ i x
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [h2 x fun j hj hxj => (hU (ne_of_mem_of_not_mem hj ha)).le_bot ⟨hxj, hx⟩]
        · have h4 : Ψ i x ∈ U i := by
            by_contra h4
            have h5 : Ψ i x = x := (Ψ i).injective (hid i _ h4)
            exact h4 (by rwa [h5])
          rw [h3 i hi x hx]
          exact hid a _ fun h5 => (hU (ne_of_mem_of_not_mem hi ha)).le_bot ⟨h4, h5⟩
  obtain ⟨Φ, h1, h2, h3⟩ := key Finset.univ
  exact ⟨Φ, h1, fun x hx => h2 x fun i _ => hx i, fun i => h3 i (Finset.mem_univ i)⟩

/-! ### The bands of a family of half tubes -/

/-- On the band the point of the model half tube depends continuously on its coordinates. -/
theorem continuousOn_point_band : ContinuousOn point band :=
  contMDiffOn_point.continuousOn.mono fun x hx => by
    obtain ⟨h1, h2⟩ := fst_ne_zero_of_mem_band hx
    exact ⟨h1, by rw [h2]; exact le_rfl⟩

/-- The band of the model half tube is connected. -/
theorem isConnected_point_band : IsConnected (point '' band) :=
  ((isConnected_univ.prod (isConnected_Icc (by norm_num))).image _
    contDiff_bandParam.continuous.continuousOn).image _ continuousOn_point_band

/-- The images of the band under half tubes are the bands of these half tubes. -/
theorem iUnion_image_band {B : Type*} {n : ℕ} (T : Fin n → Circle × EuclideanHalfSpace 3 → B) :
    ⋃ i, T i '' (point '' band) =
      {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x} := by
  ext x
  simp only [mem_iUnion]
  refine exists_congr fun i => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, p.2, hp.2, by rw [point_bandParam]⟩
  · rintro ⟨u, r, hr, rfl⟩
    refine ⟨_, ⟨_, ⟨((u : ℂ).arg / (2 * Real.pi), r), ⟨mem_univ _, hr⟩, rfl⟩, rfl⟩, ?_⟩
    rw [point_bandParam]
    simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

/-! ### Reflections of the handles -/

/-- The reflections of the disc in the coordinate axes. -/
def reflectDisc (e τ : ℤˣ) (v : Kirby.UnknotZeroTrace.Disc) : Kirby.UnknotZeroTrace.Disc :=
  Kirby.UnknotZeroTrace.toDisc !₂[((e : ℤ) : ℝ) * v.val 0, ((τ : ℤ) : ℝ) * v.val 1]

/-- Changes of signs of the coordinates preserve the norm. -/
theorem norm_reflect (e τ : ℤˣ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(!₂[((e : ℤ) : ℝ) * v 0, ((τ : ℤ) : ℝ) * v 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination v 0 ^ 2 * cast_units_mul_self e + v 1 ^ 2 * cast_units_mul_self τ

/-- The reflections of the disc in coordinates. -/
theorem val_reflectDisc (e τ : ℤˣ) (v : Kirby.UnknotZeroTrace.Disc) :
    (reflectDisc e τ v).val = !₂[((e : ℤ) : ℝ) * v.val 0, ((τ : ℤ) : ℝ) * v.val 1] :=
  Kirby.UnknotZeroTrace.val_toDisc ((norm_reflect e τ v.val).trans_le v.norm_val_le)

/-- The reflections of the disc are their own inverses. -/
theorem reflectDisc_reflectDisc (e τ : ℤˣ) (v : Kirby.UnknotZeroTrace.Disc) :
    reflectDisc e τ (reflectDisc e τ v) = v := by
  refine Kirby.UnknotZeroTrace.Disc.ext ?_
  rw [val_reflectDisc, val_reflectDisc]
  ext i
  fin_cases i
  · show ((e : ℤ) : ℝ) * (((e : ℤ) : ℝ) * v.val 0) = v.val 0
    rw [← mul_assoc, cast_units_mul_self, one_mul]
  · show ((τ : ℤ) : ℝ) * (((τ : ℤ) : ℝ) * v.val 1) = v.val 1
    rw [← mul_assoc, cast_units_mul_self, one_mul]

/-- The reflections of the disc are smooth. -/
theorem contMDiff_reflectDisc (e τ : ℤˣ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (reflectDisc e τ) := by
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[((e : ℤ) : ℝ) * v 0, ((τ : ℤ) : ℝ) * v 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    · exact contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  intro v
  have h2 := Kirby.UnknotZeroTrace.contMDiffWithinAt_toDisc_comp (s := closedBall 0 1) (p := v.val)
    h1.contDiffAt (fun q hq => (norm_reflect e τ q).trans_le (mem_closedBall_zero_iff.1 hq))
    (mem_closedBall_zero_iff.2 v.norm_val_le)
  have h3 := Kirby.UnknotZeroTrace.Disc.contMDiff_val v
  exact (h2.comp (s := univ) v h3.contMDiffWithinAt
    fun w _ => mem_closedBall_zero_iff.2 w.norm_val_le).contMDiffAt univ_mem

/-- On the half-spheres the reflections of the model half tube are reflections of the disc. -/
theorem reflect_bowl (κ e τ : ℤˣ) (u : Circle) (r : ℝ) (v : Kirby.UnknotZeroTrace.Disc) :
    reflect κ e τ (u, bowl r v.val) = (u ^ (κ : ℤ), bowl r (reflectDisc e τ v).val) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [val_reflectDisc]
  simp only [bowl, reflect, norm_reflect]
  ext i
  fin_cases i
  · rfl
  · show ((e : ℤ) : ℝ) * (2 * r * v.val 0 / (1 + ‖v.val‖ ^ 2)) =
      2 * r * (((e : ℤ) : ℝ) * v.val 0) / (1 + ‖v.val‖ ^ 2)
    ring
  · show ((τ : ℤ) : ℝ) * (2 * r * v.val 1 / (1 + ‖v.val‖ ^ 2)) =
      2 * r * (((τ : ℤ) : ℝ) * v.val 1) / (1 + ‖v.val‖ ^ 2)
    ring

/-- The reflections of a handle that go with those of its half tube. -/
theorem exists_diffeomorph_handle (κ e τ : ℤˣ) :
    ∃ ρ : (ℂ × Kirby.UnknotZeroTrace.Disc) ≃ₘ⟮𝓘(ℝ, ℂ).prod (𝓡∂ 2), 𝓘(ℝ, ℂ).prod (𝓡∂ 2)⟯
        (ℂ × Kirby.UnknotZeroTrace.Disc),
      ∀ (r : ℝ) (u : Circle) v,
        ρ (r * u, v) = ((r * (u ^ (κ : ℤ) : Circle) : ℂ), reflectDisc e τ v) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      ∀ (r : ℝ) (u : Circle), c (r * u) = r * (u ^ (κ : ℤ) : Circle) := by
    rcases Int.units_eq_one_or κ with rfl | rfl
    · exact ⟨Diffeomorph.refl _ _ _, fun r u => by simp⟩
    · refine ⟨Complex.conjCLE.toDiffeomorph, fun r u => ?_⟩
      show (starRingEnd ℂ) (r * u) = _
      rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, Units.val_neg, Units.val_one,
        zpow_neg_one]
  let d : Kirby.UnknotZeroTrace.Disc ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ Kirby.UnknotZeroTrace.Disc :=
    { toFun := reflectDisc e τ
      invFun := reflectDisc e τ
      left_inv := reflectDisc_reflectDisc e τ
      right_inv := reflectDisc_reflectDisc e τ
      contMDiff_toFun := contMDiff_reflectDisc e τ
      contMDiff_invFun := contMDiff_reflectDisc e τ }
  exact ⟨c.prodCongr d, fun r u v => Prod.ext (hc r u) rfl⟩

/-- Reflections of half tubes do not change the attaching circles. -/
theorem attachingCircles_reflect {B : Type*} {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → B} (κ e τ : Fin n → ℤˣ) :
    attachingCircles (fun i => T i ∘ reflect (κ i) (e i) (τ i)) = attachingCircles T := by
  have h0 : ∀ (κ e τ : ℤˣ) (u : Circle),
      reflect κ e τ (u, ⟨0, le_rfl⟩) = (u ^ (κ : ℤ), ⟨0, le_rfl⟩) := by
    intro κ e τ u
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i
    fin_cases i
    · rfl
    · exact mul_zero _
    · exact mul_zero _
  ext x
  refine exists_congr fun i => ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u ^ (κ i : ℤ), congrArg (T i) (h0 _ _ _ u).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u ^ (κ i : ℤ), congrArg (T i) ((h0 _ _ _ _).trans ?_)⟩
    rw [← zpow_mul, Int.units_coe_mul_self, zpow_one]

end HalfTube

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] {n n' : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B} {T' : Fin n' → Circle × EuclideanHalfSpace 3 → B}

/-- **Two families of half tubes with the same bands** agree near the attaching circles after
reflections and a diffeomorphism with support near the bands, which preserves orientation. -/
theorem IsHalfTubeFamily.exists_diffeomorph [T2Space B] [IsManifold (𝓡∂ 4) ∞ B]
    [IsManifold (𝓡∂ 4) 1 B] (hT : IsHalfTubeFamily T) (hT' : IsHalfTubeFamily T')
    (h : {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x} =
      {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T' i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x})
    {U : Set B} (hU : IsOpen U)
    (hTU : {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x} ⊆ U) :
    ∃ (σ : Fin n ≃ Fin n') (κ e τ : Fin n → ℤˣ) (Ψ : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ B),
      (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧ (∀ x ∉ U, Ψ x = x) ∧
      ∃ ε > 0, ∀ i u w, ‖w.1‖ < ε →
        Ψ (T i (u, w)) = T' (σ i) (HalfTube.reflect (κ i) (e i) (τ i) (u, w)) := by
  -- the bands are the connected components of their union
  have hcl : ∀ {n : ℕ} {T : Fin n → Circle × EuclideanHalfSpace 3 → B}, IsHalfTubeFamily T →
      (∀ i, IsConnected (T i '' (HalfTube.point '' HalfTube.band))) ∧
      (∀ i, IsClosed (T i '' (HalfTube.point '' HalfTube.band))) ∧
      Pairwise (Disjoint on fun i => T i '' (HalfTube.point '' HalfTube.band)) := by
    intro n T hT
    have hc := fun i => (hT.isLocalDiffeomorph i).contMDiff.continuous
    refine ⟨fun i => HalfTube.isConnected_point_band.image _ (hc i).continuousOn, fun i =>
      ((HalfTube.isCompact_band.image_of_continuousOn HalfTube.continuousOn_point_band).image
        (hc i)).isClosed, fun i j hij => disjoint_left.2 ?_⟩
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    exact hij (hT.injective _ _ _ _ hq.symm).1
  rw [← HalfTube.iUnion_image_band, ← HalfTube.iUnion_image_band] at h
  rw [← HalfTube.iUnion_image_band] at hTU
  obtain ⟨h1, h2, h3⟩ := hcl hT
  obtain ⟨h1', h2', h3'⟩ := hcl hT'
  obtain ⟨σ, hσ⟩ := FinitePieces.exists_equiv h1 h2 h3 h1' h2' h3' h
  -- one half tube at a time
  choose κ e τ Ψ ho hid ε hε hΨ using fun i => HalfTube.exists_diffeomorph
    (hT.isLocalDiffeomorph i) (fun p q h => (hT.injective i i p q h).2)
    (hT'.isLocalDiffeomorph (σ i)) (fun p q h => (hT'.injective _ _ p q h).2) (hσ i)
    (hU.inter (hT.isLocalDiffeomorph i).isLocalHomeomorph.isOpenMap.isOpen_range)
    (subset_inter ((subset_iUnion (fun i => T i '' (HalfTube.point '' HalfTube.band)) i).trans hTU)
      (image_subset_range _ _))
  have hd : Pairwise (Disjoint on fun i => U ∩ range (T i)) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨-, p, rfl⟩ ⟨-, q, hq⟩
    exact hij (hT.injective _ _ _ _ hq.symm).1
  obtain ⟨Φ, h4, h5, h6⟩ := HalfTube.exists_diffeomorph_of_pairwise_disjoint hd ho hid
  have h7 : ∀ i p, Φ (T i p) = Ψ i (T i p) := by
    intro i p
    by_cases hp : T i p ∈ U
    · exact h6 i _ ⟨hp, mem_range_self p⟩
    · rw [h5 _ fun j hj => hp hj.1, hid i _ fun hj => hp hj.1]
  obtain ⟨δ, hδε, hδ⟩ : ∃ δ : ℝ, (∀ i, δ < ε i) ∧ 0 < δ :=
    ((eventually_all.2 fun i => (eventually_lt_nhds (hε i)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ i, δ < ε i) ∧ δ ∈ Ioi (0 : ℝ)).exists
  refine ⟨σ, κ, e, τ, Φ, h4, fun x hx => h5 x fun i hi => hx hi.1, δ, hδ, fun i u w hw => ?_⟩
  rw [h7, hΨ i u w (hw.trans (hδε i))]

namespace IsTwoHandleAttachment

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  {f : B → X} {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}
  {f' : B → X'} {h' : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → X'}

/-- A 2-handle attached along a half tube is one attached along a reflection of it. -/
theorem exists_reflect (hX : IsTwoHandleAttachment T f h) (κ e τ : Fin n → ℤˣ) :
    ∃ h₁, IsTwoHandleAttachment (fun i => T i ∘ HalfTube.reflect (κ i) (e i) (τ i)) f h₁ := by
  choose ρ hρ using fun i => HalfTube.exists_diffeomorph_handle (κ i) (e i) (τ i)
  have h0 : ∀ i v, ρ i (0, v) = (0, HalfTube.reflectDisc (e i) (τ i) v) := fun i v => by
    simpa using hρ i 0 1 v
  refine ⟨fun i p => h i (ρ i p), ?_, ?_, fun i p => ?_, fun i u r v hr => ?_,
    fun i j v w hvw => ?_, ?_⟩
  · rw [HalfTube.attachingCircles_reflect]
    exact hX.isLocalDiffeomorphAt
  · rw [HalfTube.attachingCircles_reflect]
    exact hX.injOn
  · exact ((ρ i).isLocalDiffeomorph p).comp _ _ (hX.handle_isLocalDiffeomorph i _)
  · rw [hρ, hX.handle_eq i _ _ _ hr, comp_apply, HalfTube.reflect_bowl]
  · rw [h0, h0] at hvw
    obtain ⟨rfl, h1⟩ := hX.cocore_injective _ _ _ _ hvw
    refine ⟨rfl, ?_⟩
    rw [← HalfTube.reflectDisc_reflectDisc (e i) (τ i) v, h1, HalfTube.reflectDisc_reflectDisc]
  · rw [HalfTube.attachingCircles_reflect, hX.compl_image]
    ext x
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩
      exact ⟨HalfTube.reflectDisc (e i) (τ i) v, by rw [h0, HalfTube.reflectDisc_reflectDisc]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, by rw [h0]⟩

/-- **Uniqueness of 2-handles.**  Attaching 2-handles along two families of half tubes with the same
bands gives the same 4-manifold, by a diffeomorphism that moves only points near the bands and
preserves orientation. -/
theorem exists_diffeomorph_of_bands [T2Space B] [IsManifold (𝓡∂ 4) ∞ B] [IsManifold (𝓡∂ 4) 1 B]
    [IsManifold (𝓡∂ 4) 1 X] [IsManifold (𝓡∂ 4) 1 X'] (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h) (hT' : IsHalfTubeFamily T')
    (hX' : IsTwoHandleAttachment T' f' h')
    (hband : {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x} =
      {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T' i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x})
    {U : Set B} (hU : IsOpen U)
    (hTU : {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x} ⊆ U) :
    ∃ F : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X', (∀ x ∉ U, F (f x) = f' x) ∧
      ∀ (o : Manifold.Orientation (𝓡∂ 4) B) (oX : Manifold.Orientation (𝓡∂ 4) X)
        (oX' : Manifold.Orientation (𝓡∂ 4) X'), (∀ x ∉ attachingCircles T, o.PreservesAt oX f x) →
        (∀ x ∉ attachingCircles T', o.PreservesAt oX' f' x) → oX.Preserves oX' F := by
  obtain ⟨σ, κ, e, τ, Ψ, ho, hid, ε, hε, hΨ⟩ := hT.exists_diffeomorph hT' hband hU hTU
  obtain ⟨h₁, hY⟩ := hX'.exists_reflect (κ ∘ σ.symm) (e ∘ σ.symm) (τ ∘ σ.symm)
  have hS : ∀ i u w, ‖w.1‖ < ε → Ψ (T i (u, w)) = (T' (σ i) ∘ HalfTube.reflect
      ((κ ∘ σ.symm) (σ i)) ((e ∘ σ.symm) (σ i)) ((τ ∘ σ.symm) (σ i))) (u, w) := fun i u w hw => by
    simp only [comp_apply, σ.symm_apply_apply, hΨ i u w hw]
  obtain ⟨F, hF, -⟩ := hX.exists_diffeomorph hT hY Ψ σ hε hS
  refine ⟨F, fun x hx => ?_, fun o oX oX' h1 h2 => ?_⟩
  · rw [hF x, hid x hx]
    rintro ⟨i, u, rfl⟩
    refine hx (hTU ⟨i, u, 0, by simp, congrArg (fun w => T i (u, w)) (Subtype.ext ?_)⟩)
    ext j
    fin_cases j <;> rfl
  · refine hX.preserves hT hY h1 (by rwa [HalfTube.attachingCircles_reflect]) Ψ.isLocalDiffeomorph
      (ho o) ?_ F.isLocalDiffeomorph hF
    rintro b ⟨j, u, hj⟩
    have h0 : ‖(⟨0, le_rfl⟩ : EuclideanHalfSpace 3).1‖ < ε := by rwa [norm_zero]
    have h3 := hS (σ.symm j) u _ h0
    rw [σ.apply_symm_apply] at h3
    exact ⟨σ.symm j, u, Ψ.injective (h3.trans hj)⟩

end IsTwoHandleAttachment

end FurtherNotions.RelativeHandlebody
