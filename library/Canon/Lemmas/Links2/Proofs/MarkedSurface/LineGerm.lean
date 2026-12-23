/-
Homeomorphisms of curves made smooth at finitely many points by an isotopy.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.StatementNotions.StateSurface.LineMaps
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Homeomorphisms of curves made smooth at finitely many points

A homeomorphism of smooth curves becomes a local diffeomorphism at a given point after an isotopy
near the point which fixes it.  Isotopies near single points are put together to one isotopy which
makes a homeomorphism of manifolds smooth at finitely many points.

## Main results

* `Published2.Links.SmoothPoints.exists_isotopic_forall_isLocalDiffeomorphAt`.
* `Published2.Links.SmoothPoints.exists_isotopic_isLocalDiffeomorphAt_curve`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Published2.Links.SmoothPoints

open Canon (IsIsotopicToIdRel)

/-- An increasing function on an interval about the origin extends to an increasing bijection of
the line which is the identity off the interval from `-1` to `1`. -/
theorem exists_increasing_extension {u : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hu : StrictMonoOn u (Icc (-δ) δ)) (huc : ContinuousOn u (Icc (-δ) δ)) (hl : -1 < u (-δ))
    (hr : u δ < 1) :
    ∃ F : ℝ → ℝ, Continuous F ∧ StrictMono F ∧ (∀ x ∈ Icc (-δ) δ, F x = u x) ∧
      ∀ x, 1 ≤ |x| → F x = x := by
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ1
  set a : ℝ := (1 - u δ) / (1 - δ) with ha
  set a' : ℝ := (1 + u (-δ)) / (1 - δ) with ha'
  have ha0 : 0 < a := div_pos (by linarith) hδ'
  have ha0' : 0 < a' := div_pos (by linarith) hδ'
  have hmem : ∀ x, max (-δ) (min δ x) ∈ Icc (-δ) δ := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let F : ℝ → ℝ := fun x => u (max (-δ) (min δ x)) + a * (max δ (min 1 x) - δ) +
    a' * (max (-1) (min (-δ) x) + δ) + (max 1 x - 1) + (min (-1) x + 1)
  have hin : ∀ x ∈ Icc (-δ) δ, F x = u x := fun x hx => by
    have h1 : min δ x = x := min_eq_right hx.2
    have h2 : min 1 x = x := min_eq_right (by linarith [hx.2])
    have h3 : min (-δ) x = -δ := min_eq_left hx.1
    have h4 : min (-1) x = -1 := min_eq_left (by linarith [hx.1])
    have h5 : max (-1) (-δ) = -δ := max_eq_right (by linarith)
    have h6 : max 1 x = 1 := max_eq_left (by linarith [hx.2])
    simp only [F, h1, h2, h3, h4, h5, h6, max_eq_right hx.1, max_eq_left hx.2]
    ring
  refine ⟨F, ?_, fun x y hxy => ?_, hin, fun x hx => ?_⟩
  · have h : Continuous fun x => u (max (-δ) (min δ x)) :=
      huc.comp_continuous (by fun_prop) hmem
    exact (((h.add (by fun_prop)).add (by fun_prop)).add (by fun_prop)).add (by fun_prop)
  · have h0 : u (max (-δ) (min δ x)) ≤ u (max (-δ) (min δ y)) :=
      hu.monotoneOn (hmem x) (hmem y) (by gcongr)
    have h1 : a * (max δ (min 1 x) - δ) ≤ a * (max δ (min 1 y) - δ) := by gcongr
    have h2 : a' * (max (-1) (min (-δ) x) + δ) ≤ a' * (max (-1) (min (-δ) y) + δ) := by gcongr
    have h3 : max 1 x - 1 ≤ max 1 y - 1 := by gcongr
    have h4 : min (-1) x + 1 ≤ min (-1) y + 1 := by gcongr
    show _ + _ + _ + _ + _ < _ + _ + _ + _ + _
    rcases lt_or_ge x (-1) with hx | hx
    · have : min (-1) x < min (-1) y := by simp [min_eq_right hx.le, hx, hxy]
      linarith
    rcases lt_or_ge x (-δ) with hx1 | hx1
    · have : max (-1) (min (-δ) x) < max (-1) (min (-δ) y) := by
        simp [min_eq_right hx1.le, max_eq_right hx, hx1, hxy]
      nlinarith
    rcases lt_or_ge x δ with hx2 | hx2
    · have := hu (hmem x) (hmem y) (by
        simp [min_eq_right hx2.le, max_eq_right hx1, hx2, hxy])
      linarith
    rcases lt_or_ge x 1 with hx3 | hx3
    · have : max δ (min 1 x) < max δ (min 1 y) := by
        simp [min_eq_right hx3.le, max_eq_right hx2, hx3, hxy]
      nlinarith
    · have : max 1 x < max 1 y := by simp [max_eq_right hx3, hxy]
      linarith
  · rcases le_abs.1 hx with hx | hx
    · have h1 : min δ x = δ := min_eq_left (by linarith)
      have h2 : min (-δ) x = -δ := min_eq_left (by linarith)
      have h3 : min (-1) x = -1 := min_eq_left (by linarith)
      simp only [F, h1, h2, h3, min_eq_left hx, max_eq_right hx, max_eq_right hδ1.le,
        max_eq_right (show -δ ≤ δ by linarith), max_eq_right (show -1 ≤ -δ by linarith), ha]
      field_simp
      ring
    · have h1 : min δ x = x := min_eq_right (by linarith)
      have h2 : min (-δ) x = x := min_eq_right (by linarith)
      have h3 : min (-1) x = x := min_eq_right (by linarith)
      have h4 : min 1 x = x := min_eq_right (by linarith)
      simp only [F, h1, h2, h3, h4, max_eq_left (show x ≤ 1 by linarith),
        max_eq_left (show x ≤ δ by linarith), max_eq_left (show x ≤ -δ by linarith),
        max_eq_left (show x ≤ -1 by linarith), ha']
      field_simp
      ring

/-- An increasing bijection of the line which fixes the origin and the points off the unit interval
about it is isotopic to the identity with these points fixed. -/
theorem exists_isIsotopicToIdRel_line {F : ℝ → ℝ} (hF : Continuous F) (hm : StrictMono F)
    (h0 : F 0 = 0) (h1 : ∀ x, 1 ≤ |x| → F x = x) :
    ∃ f : ℝ ≃ₜ ℝ, IsIsotopicToIdRel ({0} ∪ {x | 1 ≤ |x|}) f ∧ ∀ x, f x = F x := by
  have hbd : ∀ x, |F x - x| ≤ 2 := fun x => by
    by_cases hx : 1 ≤ |x|
    · simp [h1 x hx]
    · have hx' := abs_lt.1 (not_le.1 hx)
      have h2 := hm hx'.1
      have h3 := hm hx'.2
      rw [h1 (-1) (by simp)] at h2
      rw [h1 1 (by simp)] at h3
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsurj : ∀ s : I, Surjective fun x => x + s * (F x - x) := fun s =>
    StatementNotions.StateSurfaceGuts.surjective_of_abs_sub_le (C := 2) (by fun_prop) fun x => by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans (hbd x)
  have hmono : ∀ s : I, StrictMono fun x => x + s * (F x - x) := fun s x y hxy => by
    have h2 := hm hxy
    show x + s * (F x - x) < y + s * (F y - y)
    rcases s.2.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [s.2.2]
  obtain ⟨Φ, hΦ⟩ := StatementNotions.StateSurfaceGuts.exists_homeomorph_of_strictMono
    (Y := I) (f := fun s x => x + s * (F x - x)) (by fun_prop) hmono hsurj
  refine ⟨(hm.orderIsoOfSurjective F (by simpa using hsurj 1)).toHomeomorph,
    ⟨Φ, fun p => by rw [hΦ], fun x => by simp [hΦ], fun x => by simp [hΦ], fun s x hx => ?_⟩,
    fun x => rfl⟩
  have hFx : F x = x := by
    rcases hx with rfl | hx
    exacts [h0, h1 x hx]
  simp [hΦ, hFx]

/-- The end of an isotopy which fixes a set fixes the set. -/
theorem apply_eq_of_isIsotopicToIdRel {X : Type*} [TopologicalSpace X] {A : Set X} {e : X ≃ₜ X}
    (he : IsIsotopicToIdRel A e) {x : X} (hx : x ∈ A) : e x = x := by
  obtain ⟨F, -, -, h1, hA⟩ := he
  exact congrArg Prod.snd ((h1 x).symm.trans (hA 1 x hx))

/-- **Finitely many points.**  If homeomorphisms become local diffeomorphisms at each single point
of a finite set by isotopies near it which fix it, they do so at all its points by one isotopy which
fixes these points and a given closed set without them. -/
theorem exists_isotopic_forall_isLocalDiffeomorphAt {E H E' H' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [T3Space M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {P N : Set M}
    (hP : P.Finite) (hN : IsClosed N) (hPN : Disjoint P N)
    (h : ∀ b : M ≃ₜ M', ∀ p ∈ P, ∀ U ∈ 𝓝 p, ∃ e : M ≃ₜ M, IsIsotopicToIdRel (insert p Uᶜ) e ∧
      IsLocalDiffeomorphAt J J' ∞ (b ∘ e) p) (b : M ≃ₜ M') :
    ∃ e : M ≃ₜ M, IsIsotopicToIdRel (P ∪ N) e ∧ ∀ p ∈ P, IsLocalDiffeomorphAt J J' ∞ (b ∘ e) p := by
  refine hP.induction_on_subset (motive := fun s _ => ∃ e : M ≃ₜ M, IsIsotopicToIdRel (P ∪ N) e ∧
    ∀ p ∈ s, IsLocalDiffeomorphAt J J' ∞ (b ∘ e) p) P ?_ ?_
  · exact ⟨Homeomorph.refl M, Canon.isIsotopicToIdRel_refl _,
      fun p hp => absurd hp (notMem_empty p)⟩
  · rintro p s hp hs hps ⟨e, he, hes⟩
    have hcl : IsClosed ((P \ {p}) ∪ N) := (hP.sdiff.isClosed).union hN
    obtain ⟨C, ⟨hCp, hCc⟩, hC⟩ := (closed_nhds_basis p).mem_iff.1 (hcl.isOpen_compl.mem_nhds
      (show p ∈ ((P \ {p}) ∪ N)ᶜ from fun h => h.elim (fun h => h.2 rfl)
        fun h => disjoint_left.1 hPN hp h))
    obtain ⟨e', he', hep⟩ := h (e.trans b) p hp C hCp
    refine ⟨e'.trans e, (he'.mono fun x hx => ?_).trans he, fun q hq => ?_⟩
    · by_cases hxp : x = p
      · exact .inl hxp
      · exact .inr fun hxC => hC hxC (hx.imp_left fun h => ⟨h, hxp⟩)
    · rcases hq with rfl | hq
      · exact hep
      · have hqC : q ∉ C := fun hqC => hC hqC (.inl ⟨hs hq, fun h => hps (h ▸ hq)⟩)
        refine (hes q hq).congr_of_eventuallyEq ?_
        filter_upwards [hCc.isOpen_compl.mem_nhds hqC] with x hx
        exact congrArg (b ∘ e) (apply_eq_of_isIsotopicToIdRel he' (.inr hx))

section Curve

variable {B B' : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
  [IsManifold (𝓡 1) ∞ B] [TopologicalSpace B'] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B']
  [IsManifold (𝓡 1) ∞ B']

omit [T2Space B] in
/-- A point of a curve is the centre of a smooth parameter. -/
theorem exists_lineChart (p : B) : ∃ j : ℝ → B, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ j ∧
    IsOpenEmbedding j ∧ j 0 = p := by
  obtain ⟨i, hi, hinj, hi0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 1)) p
  let L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hj : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (i ∘ L) := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (L.toDiffeomorph.isLocalDiffeomorph x) (hi (L x))
  exact ⟨i ∘ L, hj, .of_continuous_injective_isOpenMap hj.contMDiff.continuous
    (hinj.comp L.injective) hj.isOpenMap, by simp [hi0]⟩

/-- **One point of a curve.**  A homeomorphism of curves becomes a local diffeomorphism at a given
point after an isotopy which fixes the point and all points off a given neighbourhood of it. -/
theorem exists_isotopic_isLocalDiffeomorphAt_curve (b : B ≃ₜ B') (p : B) {U : Set B}
    (hU : U ∈ 𝓝 p) : ∃ e : B ≃ₜ B, IsIsotopicToIdRel (insert p Uᶜ) e ∧
      IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (b ∘ e) p := by
  obtain ⟨j₀, hj₀, hj₀e, hj₀0⟩ := exists_lineChart p
  obtain ⟨j', hj', hj'e, hj'0⟩ := exists_lineChart (b p)
  -- a parameter whose unit interval lies in the neighbourhood
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, |x| ≤ ρ → j₀ x ∈ U := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1
      (hj₀e.continuous.continuousAt.preimage_mem_nhds (hj₀0.symm ▸ hU : U ∈ 𝓝 (j₀ 0)))
    exact ⟨ε / 2, half_pos hε, fun x hx => h (by simpa using lt_of_le_of_lt hx (half_lt_self hε))⟩
  let m : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ρ hρ.ne')
  have hm : ∀ x, m x = x * ρ := fun x => by simp [m]
  set j : ℝ → B := j₀ ∘ m
  have hj : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ j := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (m.toDiffeomorph.isLocalDiffeomorph x) (hj₀ (m x))
  have hje : IsOpenEmbedding j := hj₀e.comp m.toHomeomorph.isOpenEmbedding
  have hj0 : j 0 = p := by simp [j, hj₀0]
  have hjU : ∀ x, |x| ≤ 1 → j x ∈ U := fun x hx => hρU _ (by
    rw [hm, abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_left hρ.le hx)
  -- the inverse of the homeomorphism in the parameters
  let v : ℝ → ℝ := fun x => (hje.toOpenPartialHomeomorph j).symm (b.symm (j' x))
  set S : Set ℝ := {x | b.symm (j' x) ∈ range j}
  have hS : IsOpen S := hje.isOpen_range.preimage (b.symm.continuous.comp hj'e.continuous)
  have hv : ∀ x ∈ S, j (v x) = b.symm (j' x) := fun x hx =>
    (hje.toOpenPartialHomeomorph j).right_inv (by rwa [hje.toOpenPartialHomeomorph_target])
  have hvc : ContinuousOn v S := (hje.toOpenPartialHomeomorph j).continuousOn_symm.comp
    (b.symm.continuous.comp hj'e.continuous).continuousOn fun x hx => by
      rwa [hje.toOpenPartialHomeomorph_target]
  have hS0 : (0 : ℝ) ∈ S := ⟨0, by rw [hj0, hj'0, b.symm_apply_apply]⟩
  have hv0 : v 0 = 0 := hje.injective (by rw [hv 0 hS0, hj0, hj'0, b.symm_apply_apply])
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 (inter_mem (hS.mem_nhds hS0)
    ((hvc.continuousAt (hS.mem_nhds hS0)).preimage_mem_nhds
      (by rw [hv0]; exact Ioo_mem_nhds (by norm_num) (by norm_num) : Ioo (-1 : ℝ) 1 ∈ 𝓝 (v 0))))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min one_pos hε)
  obtain ⟨hδ1, hδε⟩ := lt_min_iff.1 hδ'
  have hsub : ∀ x ∈ Icc (-δ) δ, x ∈ S ∧ v x ∈ Ioo (-1 : ℝ) 1 := fun x hx =>
    hεS (by simpa using lt_of_le_of_lt (abs_le.2 hx) hδε)
  have hinj : InjOn v (Icc (-δ) δ) := fun x hx y hy h => hj'e.injective (b.symm.injective (by
    rw [← hv x (hsub x hx).1, ← hv y (hsub y hy).1, h]))
  obtain ⟨c, hc, hmono⟩ : ∃ c : ℝ, c * c = 1 ∧ StrictMonoOn (fun x => v (c * x)) (Icc (-δ) δ) := by
    rcases (hvc.mono fun x hx => (hsub x hx).1).strictMonoOn_of_injOn_Icc' (by linarith) hinj
      with h | h
    · exact ⟨1, one_mul 1, by simpa using h⟩
    · refine ⟨-1, by norm_num, fun x hx y hy hxy => h ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_⟩ <;>
        linarith [hx.1, hx.2, hy.1, hy.2]
  have hcm : ∀ x ∈ Icc (-δ) δ, c * x ∈ Icc (-δ) δ := fun x hx => abs_le.1 (by
    have h1 : |c| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg c) two_ne_zero).1 (by
      rw [sq_abs, sq, hc])
    rw [abs_mul, h1, one_mul]
    exact abs_le.2 hx)
  obtain ⟨F, hFc, hFm, hFu, hF1⟩ := exists_increasing_extension hδ hδ1 hmono
    (hvc.comp (by fun_prop) fun x hx => (hsub _ (hcm x hx)).1)
    (hsub _ (hcm _ ⟨le_rfl, by linarith⟩)).2.1 (hsub _ (hcm _ ⟨by linarith, le_rfl⟩)).2.2
  have hF0 : F 0 = 0 := by rw [hFu 0 ⟨by linarith, hδ.le⟩, mul_zero, hv0]
  obtain ⟨f, hf, hfF⟩ := exists_isIsotopicToIdRel_line hFc hFm hF0 hF1
  obtain ⟨T, hT, hTj, -⟩ := hf.exists_extend hje (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun x hx => .inr (le_of_not_ge fun h => hx (abs_le.1 h))
  refine ⟨T, hT.mono ?_, ?_⟩
  · rintro x (rfl | hx)
    · exact .inr ⟨0, .inl rfl, hj0⟩
    · exact .inl fun ⟨y, hy, hyx⟩ => hx (hyx ▸ hjU y (abs_le.2 hy))
  · rw [← hj0]
    refine (hj 0).of_comp_right ?_
    have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have h := IsLocalDiffeomorphAt.comp (n := ∞) _ _
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc0)).toDiffeomorph.isLocalDiffeomorph 0)
      (hj' _)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hδ) hδ] with x hx
    show b (T (j x)) = j' (x * c)
    rw [hTj, hfF, hFu x hx, hv _ (hsub _ (hcm x hx)).1, b.apply_symm_apply, mul_comm]

end Curve

end Published2.Links.SmoothPoints
