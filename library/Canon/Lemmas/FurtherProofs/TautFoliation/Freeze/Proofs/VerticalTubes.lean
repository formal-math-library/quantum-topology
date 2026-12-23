/-
A contact form made vertical near arcs of orbits.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.FlowChart
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.LocalVertical

/-!
# A contact form made vertical near arcs of orbits

A contact form `l` is positive on a field `X`.  Near finitely many disjoint arcs of orbits of `X` it
is changed so that `X` spans the kernel of its differential.  The new form is near to `l`, its Reeb
vectors are near to the cones spanned by `X` and the old ones, and where `X` spanned the kernel
already, it still does, away from the ends of the arcs.

## Main results

* `FurtherProofs.TautFoliation.exists_vertical_tube`: one arc;
* `FurtherProofs.TautFoliation.exists_vertical_tubes`: several arcs.
-/

open Set Filter Canon
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {o : Manifold.Orientation (𝓡 3) M} {X : M → Space3}
  {e : M → E} {x : M} {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ε k T : ℝ}
  {φ : OpenPartialHomeomorph M Space3} {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {V : Set Space3}

/-- If the horizontal plane at the origin is the kernel of a contact form, then the horizontal part
of its differential at the origin has the sign of the contact volume along the whole axis. -/
theorem pos_of_axis (ha : ContDiff ℝ ∞ a) (h0 : 0 < a 0 ![unitFrame 2])
    (h : ∀ v : Space3, a 0 ![v] = a 0 ![unitFrame 2] * v 2)
    (hv : ∀ t ∈ Icc 0 T, volumeOf a (t • unitFrame 2) ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < volumeOf a (t • unitFrame 2) * extDeriv a 0 ![unitFrame 0, unitFrame 1] := by
  have h1 : volumeOf a 0 = a 0 ![unitFrame 2] * extDeriv a 0 ![unitFrame 0, unitFrame 1] := by
    rw [volumeOf, h, kernelVector_apply]
    simp [unitFrame]
  have h2 := hv 0 ⟨le_rfl, ht.1.trans ht.2⟩
  rw [zero_smul, h1] at h2
  have h3 := right_ne_zero_of_mul h2
  set g := extDeriv a 0 ![unitFrame 0, unitFrame 1]
  have hc : Continuous fun s : ℝ => volumeOf a (s • unitFrame 2) * g :=
    ((continuous_volumeOf ha).comp (by fun_prop)).mul continuous_const
  by_contra h4
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 hc.continuousOn (a := 0) ⟨not_lt.1 h4, by
    rw [zero_smul, h1]
    have : 0 < g ^ 2 := by positivity
    nlinarith⟩
  exact (mul_ne_zero (hv s ⟨hs.1, hs.2.trans ht.2⟩) h3) hs0

/-- The points of a tube are near to the axis. -/
theorem exists_dist_le_of_mem_tube {δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) {y : Space3}
    (hy : ‖flat y‖ ≤ δ) (hy2 : y 2 ∈ Icc (0 - δ) (T + δ)) :
    ∃ t ∈ Icc 0 T, dist y (t • unitFrame 2) ≤ 2 * δ := by
  obtain ⟨t, ht, h⟩ : ∃ t ∈ Icc 0 T, |y 2 - t| ≤ δ := by
    rcases le_total (y 2) 0 with h | h
    · exact ⟨0, ⟨le_rfl, hT⟩, abs_le.2 ⟨by linarith [hy2.1], by linarith⟩⟩
    · rcases le_total (y 2) T with h' | h'
      · exact ⟨y 2, ⟨h, h'⟩, by rwa [sub_self, abs_zero]⟩
      · exact ⟨T, ⟨hT, le_rfl⟩, abs_le.2 ⟨by linarith, by linarith [hy2.2]⟩⟩
  refine ⟨t, ht, ?_⟩
  have h1 : y - t • unitFrame 2 = flat y + (y 2 - t) • unitFrame 2 := by
    rw [flat_apply]
    change _ = y - y 2 • unitFrame 2 + _
    module
  have h2 : ‖unitFrame 2‖ = 1 := by simp [unitFrame]
  rw [dist_eq_norm, h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, h2, mul_one, Real.norm_eq_abs]
  linarith

/-- A thin tube about a part of the axis lies in a given neighbourhood. -/
theorem exists_tube_subset {N : Set Space3} (hT : 0 ≤ T)
    (hN : ∀ t ∈ Icc 0 T, N ∈ 𝓝 (t • unitFrame 2)) :
    ∃ δ > 0, ∀ y : Space3, ‖flat y‖ ≤ δ → y 2 ∈ Icc (0 - δ) (T + δ) → y ∈ N := by
  obtain ⟨δ, hδ, h⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image
    (f := fun t : ℝ => t • unitFrame 2) (by fun_prop)).exists_thickening_subset_open
    (isOpen_interior (s := N)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hN t ht))
  refine ⟨δ / 3, by positivity, fun y hy hy2 => ?_⟩
  obtain ⟨t, ht, h1⟩ := exists_dist_le_of_mem_tube (by positivity) hT hy hy2
  exact interior_subset (h (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ht, by linarith⟩))

/-- A contact form is made vertical near one arc of an orbit. -/
theorem exists_vertical_tube [T2Space M] {Θ : ℝ → M → M} (hΘ : IsFlowOf Θ X)
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    (hl : Manifold3.IsContactForm o l) (hlX : ∀ x, 0 < l x ![X x]) {K : Set M} (hK : IsClosed K)
    (hKl : K ⊆ interior (verticalSet X l)) (hε : 0 < ε) (hT : 0 ≤ T)
    (hinj : InjOn (fun s => Θ s x) (Icc 0 T)) (h0 : x ∉ K) (h1 : Θ T x ∉ K) {W : Set M}
    (hW : ∀ t ∈ Icc 0 T, W ∈ 𝓝 (Θ t x)) :
    ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) l' ∧
      (∀ z ∉ W, ∀ᶠ y in 𝓝 z, l' y = l y) ∧ K ⊆ interior (verticalSet X l') ∧
        (∀ t ∈ Icc 0 T, Θ t x ∈ interior (verticalSet X l')) ∧ ∀ z, IsNearAt o e ε X l l' z := by
  obtain ⟨φ, hφ, hφX, hφT, hφ0⟩ := exists_flowChart_arc hΘ hT hinj (hlX x).ne'
  have hseg : IsCompact ((fun t : ℝ => t • unitFrame 2) '' Icc 0 T) :=
    isCompact_Icc.image (by fun_prop)
  have hsingle : ∀ t : ℝ, (EuclideanSpace.single 2 t : Space3) = t • unitFrame 2 := fun t => by
    ext i
    simp [unitFrame]
  have hφt : ∀ t ∈ Icc 0 T, Θ t x ∈ φ.source ∧ φ (Θ t x) = t • unitFrame 2 := fun t ht =>
    ⟨(hφT t ht).1, (hφT t ht).2.trans (hsingle t)⟩
  obtain ⟨a, V, hV, h⟩ := exists_isReading hl.1 hφ one_pos
    (fun x hx => (hφX x hx).trans (hsingle 1)) hseg (by
      rintro _ ⟨t, ht, rfl⟩
      have := φ.map_source (hφt t ht).1
      rwa [(hφt t ht).2] at this)
  have hVt : ∀ t ∈ Icc 0 T, t • unitFrame 2 ∈ V := fun t ht => hV (mem_image_of_mem _ ht)
  obtain ⟨hx, hx0⟩ := hφt 0 ⟨le_rfl, hT⟩
  rw [hΘ.map_zero, zero_smul] at hx0
  rw [hΘ.map_zero] at hx
  have h0V : (0 : Space3) ∈ V := by
    have := hVt 0 ⟨le_rfl, hT⟩
    rwa [zero_smul] at this
  -- the sign of the differential along the axis
  have hpos : ∀ t ∈ Icc 0 T,
      0 < volumeOf a (t • unitFrame 2) * extDeriv a 0 ![unitFrame 0, unitFrame 1] := fun t ht => by
    obtain ⟨D, hD, -, h2⟩ := h.exists_equiv he hx
    have h3 := (h2 l a h.contDiff (h.eventually_eq_pullback hx (hx0.symm ▸ h0V))).1
    rw [hx0] at h3
    have h4 : l x ![X x] = a 0 ![unitFrame 2] := by
      rw [h3, hD, h.vertical x hx, one_smul]
    refine pos_of_axis h.contDiff (h4 ▸ hlX x) (fun v => ?_) (fun t ht => ?_) ht
    · have h5 := hφ0 (D.symm v)
      rw [h4, ← hD, D.apply_symm_apply] at h5
      rw [← h5, h3, D.apply_symm_apply]
    · rw [← (hφt t ht).2]
      exact h.volumeOf_ne_zero hl (hφt t ht).1 ((hφt t ht).2.symm ▸ hVt t ht)
  obtain ⟨η, hη, hloc⟩ := h.exists_pos_forall_isNearAt hl hlX he hed hε
    (B := (fun t : ℝ => ((0 : Space3), t • unitFrame 2)) '' Icc 0 T)
    (isCompact_Icc.image (by fun_prop)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact hVt t ht) (by
      rintro _ ⟨t, ht, rfl⟩
      exact hpos t ht)
  -- the points at which the reading is vertical
  let G : Set Space3 := V ∩ (φ.target ∩ φ.symm ⁻¹' interior (verticalSet X l))
  have hG : IsOpen G := h.isOpen.inter (φ.symm.isOpen_inter_preimage isOpen_interior)
  have hGv : ∀ y ∈ G, ∀ v, extDeriv a y ![unitFrame 2, v] = 0 := fun y ⟨hyV, hyt, hy⟩ v => by
    obtain ⟨D, hD, -, h2⟩ := h.exists_equiv he (φ.map_target hyt)
    have h3 := (h2 l a h.contDiff (h.eventually_eq_pullback (φ.map_target hyt)
      ((φ.right_inv hyt).symm ▸ hyV))).2 (X (φ.symm y)) (D.symm v)
    rw [D.apply_symm_apply, hD, h.vertical _ (φ.map_target hyt), one_smul, φ.right_inv hyt] at h3
    exact h3.symm.trans (interior_subset hy _)
  have hN : ∀ t ∈ Icc 0 T, {y : Space3 | y ∈ V ∧ φ.symm y ∈ W ∧
      (φ.symm y ∈ K → y 2 ∈ Ioo 0 T ∧ y ∈ G ∧ y 2 • unitFrame 2 ∈ G)} ∈ 𝓝 (t • unitFrame 2) :=
    fun t ht => by
      have hp : t • unitFrame 2 ∈ φ.target := h.subset_target (hVt t ht)
      have hs : φ.symm (t • unitFrame 2) = Θ t x := by
        rw [← (hφt t ht).2, φ.left_inv (hφt t ht).1]
      have hc := φ.continuousAt_symm hp
      have h2 : ∀ᶠ y in 𝓝 (t • unitFrame 2), φ.symm y ∈ K →
          y 2 ∈ Ioo 0 T ∧ y ∈ G ∧ y 2 • unitFrame 2 ∈ G := by
        by_cases hK' : Θ t x ∈ K
        · have ht' : t ∈ Ioo 0 T := ⟨ht.1.lt_of_ne fun h2 => h0 (by
            rwa [← h2, hΘ.map_zero] at hK'), ht.2.lt_of_ne fun h2 => h1 (h2 ▸ hK')⟩
          have h3 : t • unitFrame 2 ∈ G := ⟨hVt t ht, hp, by
            rw [mem_preimage, hs]
            exact hKl hK'⟩
          have h4 : (t • unitFrame 2) 2 = t := by simp [unitFrame]
          have hc2 : Continuous fun y : Space3 => y 2 := by fun_prop
          filter_upwards [hc2.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (h4.symm ▸ ht')),
            hG.mem_nhds h3, (hc2.smul continuous_const).continuousAt.eventually_mem
              (hG.mem_nhds (h4.symm ▸ h3))] with y h5 h6 h7 _ using ⟨h5, h6, h7⟩
        · exact (hc.eventually_mem (hK.isOpen_compl.mem_nhds (hs.symm ▸ hK'))).mono
            fun y hy hy' => absurd hy' hy
      filter_upwards [h.isOpen.mem_nhds (hVt t ht), hc.eventually_mem (hs.symm ▸ hW t ht), h2]
        with y h3 h4 h5 using ⟨h3, h4, h5⟩
  obtain ⟨δ, hδ, hδN⟩ := exists_tube_subset hT hN
  -- the change in the chart
  obtain ⟨σ, hσ, hσδ, hση⟩ : ∃ σ > 0, σ ≤ δ ∧ 2 * σ < η :=
    ⟨min δ (η / 3), by positivity, min_le_left _ _, by linarith [min_le_right δ (η / 3)]⟩
  obtain ⟨a', ha', ha'0, ⟨ρ, hρ, ha'1⟩, ha'2⟩ := exists_vertical_near_axis h.contDiff 0 T hσ
  have hQ : ∀ y : Space3, ‖flat y‖ ≤ σ ∧ y 2 ∈ Icc (0 - σ) (T + σ) → y ∈ V ∧ φ.symm y ∈ W ∧
      (φ.symm y ∈ K → y 2 ∈ Ioo 0 T ∧ y ∈ G ∧ y 2 • unitFrame 2 ∈ G) := fun y hy =>
    hδN y (hy.1.trans hσδ) ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
  obtain ⟨l', hl', hl0, hl1, hl2⟩ := hloc {y | ‖flat y‖ ≤ σ ∧ y 2 ∈ Icc (0 - σ) (T + σ)}
    (fun y hy => (hQ y hy).1) (isCompact_tube _ _ _).1 a' ha'
    (fun y hy => by_contra fun h2 => hy (ha'0 y h2)) fun y hy => by
      obtain ⟨u, hu⟩ := ha'2 y
      obtain ⟨t, ht, h2⟩ := exists_dist_le_of_mem_tube hσ.le hT hy.1 hy.2
      refine ⟨_, mem_image_of_mem _ ht, flat y, u, ?_, h2.trans_lt hση, hu.mono (by linarith)⟩
      rw [dist_zero_right]
      exact hy.1.trans_lt (by linarith)
  -- where the new form is vertical
  have key : ∀ z ∈ φ.source, φ z ∈ V → (∀ᶠ y in 𝓝 (φ z), y 2 ∈ Icc (0 - ρ) (T + ρ) ∧
      (‖flat y‖ < ρ ∨ y ∈ G ∧ y 2 • unitFrame 2 ∈ G)) → z ∈ interior (verticalSet X l') :=
    fun z hz hzV h2 => by
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [φ.open_source.mem_nhds hz, (φ.continuousAt hz).eventually h2,
        (φ.continuousAt hz).eventually_mem (h.isOpen.mem_nhds hzV)] with w h3 ⟨h4, h5⟩ h6
      exact hl1 w h3 h6 (ha'1 _ h4 (h5.imp_right fun h7 => ⟨hGv _ h7.1, hGv _ h7.2⟩))
  have hc2 : Continuous fun y : Space3 => y 2 := by fun_prop
  refine ⟨l', hl', fun z hz => hl0 z fun hzQ => ?_, fun z hz => ?_, fun t ht => ?_, hl2⟩
  · obtain ⟨y, hy, rfl⟩ := hzQ
    exact hz (hQ y hy).2.1
  · by_cases hzQ : z ∈ φ.symm '' {y | ‖flat y‖ ≤ σ ∧ y 2 ∈ Icc (0 - σ) (T + σ)}
    · obtain ⟨y, hy, rfl⟩ := hzQ
      obtain ⟨h2, -, h3⟩ := hQ y hy
      obtain ⟨h4, h5, h6⟩ := h3 hz
      have hyt := h.subset_target h2
      refine key _ (φ.map_target hyt) ((φ.right_inv hyt).symm ▸ h2) ?_
      rw [φ.right_inv hyt]
      filter_upwards [hc2.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h4), hG.mem_nhds h5,
        (hc2.smul continuous_const).continuousAt.eventually_mem (hG.mem_nhds h6)] with w h7 h8 h9
      exact ⟨⟨by linarith [h7.1], by linarith [h7.2]⟩, Or.inr ⟨h8, h9⟩⟩
    · exact mem_interior_verticalSet (hKl hz) ((hl0 z hzQ).mono fun w hw => hw.symm)
  · refine key _ (hφt t ht).1 ((hφt t ht).2.symm ▸ hVt t ht) ?_
    rw [(hφt t ht).2]
    have h2 : (t • unitFrame 2) 2 = t := by simp [unitFrame]
    have h3 : ‖flat (t • unitFrame 2)‖ < ρ := by
      rw [map_smul, show flat (unitFrame 2) = 0 from flat_vertical, smul_zero, norm_zero]
      exact hρ
    have h4 : (t • unitFrame 2) 2 ∈ Ioo (0 - ρ) (T + ρ) := by
      rw [h2]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    filter_upwards [hc2.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h4),
      flat.continuous.norm.continuousAt.eventually_lt continuousAt_const h3] with w h5 h6
    exact ⟨Ioo_subset_Icc_self h5, Or.inl h6⟩

/-- **A contact form made vertical near arcs of orbits** of the field, without harm to a closed set
near which it is vertical already and in which no arc ends. -/
theorem exists_vertical_tubes [T2Space M] {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    (hl : Manifold3.IsContactForm o l) (hlX : ∀ x, 0 < l x ![X x]) {K : Set M} (hK : IsClosed K)
    (hKl : K ⊆ interior (verticalSet X l)) {ε : ℝ} (hε : 0 < ε) {Z : Set M} (hZ : Z.Finite)
    {u v : M → ℝ} (huv : ∀ x ∈ Z, u x < v x)
    (hinj : ∀ x ∈ Z, ∀ s ∈ Icc (u x) (v x), ∀ y ∈ Z, ∀ t ∈ Icc (u y) (v y), φ s x = φ t y →
      x = y ∧ s = t) (hu : ∀ x ∈ Z, φ (u x) x ∉ K) (hv : ∀ x ∈ Z, φ (v x) x ∉ K) :
    ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold3.IsContactForm o l' ∧
      (∀ x, 0 < l' x ![X x]) ∧ IsNear e ε X l l' ∧ K ⊆ interior (verticalSet X l') ∧
        ∀ x ∈ Z, ∀ t ∈ Icc (u x) (v x), φ t x ∈ interior (verticalSet X l') := by
  have : Finite Z := hZ
  -- disjoint neighbourhoods of the arcs
  have hcomp : ∀ x, IsCompact ((fun t => φ t x) '' Icc (u x) (v x)) := fun x =>
    isCompact_Icc.image (hφ.contMDiff.continuous.comp (f := fun t : ℝ => ((t, x) : ℝ × M))
      (by fun_prop))
  obtain ⟨W, hW, hWd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun x : Z => 𝓝ˢ ((fun t => φ t x.1) '' Icc (u x) (v x))) fun x y hxy =>
      separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact (hcomp x) (hcomp y)
        (disjoint_left.2 fun z hz hz' => by
          obtain ⟨s, hs, rfl⟩ := hz
          obtain ⟨t, ht, h⟩ := hz'
          exact hxy (Subtype.ext (hinj x x.2 s hs y y.2 t ht h.symm).1)))
  have hmem : ∀ x : Z, ∀ t ∈ Icc 0 (v x - u x), t + u x ∈ Icc (u x) (v x) := fun x t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  choose l' hl' hl0 hlK hlv hln using fun x : Z => exists_vertical_tube (x := φ (u x) x)
    (T := v x - u x) hφ he hed hl hlX hK hKl hε (sub_nonneg.2 (huv x x.2).le)
    (fun s hs t ht h => by
      simp only [← hφ.map_add] at h
      exact add_right_cancel (hinj x x.2 _ (hmem x s hs) x x.2 _ (hmem x t ht) h).2)
    (hu x x.2) (by
      rw [← hφ.map_add, sub_add_cancel]
      exact hv x x.2) (W := W x) (fun t ht => by
      rw [← hφ.map_add]
      exact mem_nhdsSet_iff_forall.1 (hW x) _ (mem_image_of_mem _ (hmem x t ht)))
  obtain ⟨m, hm, hmX, hmn, hmi, hml⟩ := exists_isNear_of_changes hl hlX hε.le hWd hl' hl0 hln
  refine ⟨m, hm, hmX, hmn, fun z hz => ?_, fun x hx t ht => ?_⟩
  · by_cases h : ∃ x, z ∈ W x
    · obtain ⟨x, hx⟩ := h
      exact mem_interior_verticalSet (hlK x hz) ((hmi x z fun y hy hy' =>
        disjoint_left.1 (hWd hy) hy' hx).mono fun w hw => hw.symm)
    · exact mem_interior_verticalSet (hKl hz) ((hml z fun x hx => h ⟨x, hx⟩).mono
        fun w hw => hw.symm)
  · have h1 := hlv ⟨x, hx⟩ (t - u x) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← hφ.map_add, sub_add_cancel] at h1
    have h2 : φ t x ∈ W ⟨x, hx⟩ := subset_of_mem_nhdsSet (hW ⟨x, hx⟩) (mem_image_of_mem _ ht)
    exact mem_interior_verticalSet h1 ((hmi ⟨x, hx⟩ _ fun y hy hy' =>
      disjoint_left.1 (hWd hy) hy' h2).mono fun w hw => hw.symm)

end FurtherProofs.TautFoliation
