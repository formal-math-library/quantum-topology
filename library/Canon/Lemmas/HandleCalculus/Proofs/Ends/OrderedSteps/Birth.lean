/-
A birth carried to an ordered function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.BirthTransport
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.Rearrangements
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.SmallBirth
import Canon.Lemmas.Manifold.MovePoints

/-!
# A birth carried to an ordered function

A birth inserted in a tame Morse function is carried along a tame path of Morse functions and
moved to any regular point of its component.  An ordered function takes in each component values
on both sides of `[0, 1]`, so for an index `j` there is a regular point at which a small birth of
the indices `j` and `j + 1` leaves it ordered.  Hence a birth in a function gives an ordered step
from each ordered function joined to it by a tame path of Morse functions.

## Main results

* `HandleCalculus.IsBirth.exists_at_point`: the birth moved to a regular point;
* `HandleCalculus.IsBirth.exists_of_areMorseHomotopic`: the birth carried along a path;
* `HandleCalculus.Ends.IsOrdered.exists_center`: where it is inserted in an ordered function;
* `HandleCalculus.IsBirth.exists_isOrderedStep`: the ordered step;
* `HandleCalculus.Ends.IsRearrangement.areMorseHomotopic`: a rearrangement is so joined.
-/

noncomputable section

open Set Filter Function Metric Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

section Extremum

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M} {i : ℕ} {e : OpenPartialHomeomorph M (Coords n)}

/-- A local extremum of a smooth function is critical. -/
theorem isCriticalPoint_of_isLocalExtr (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsLocalExtr f p) : IsCriticalPoint (𝓡 n) f p := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hc := e.continuousAt_symm (mem_chart_target _ p)
  have hep : e.symm (e p) = p := e.left_inv (mem_chart_source _ p)
  have hm' : IsLocalExtr (f ∘ e.symm) (e p) := by
    rw [← hep] at hm
    exact IsExtrFilter.comp_tendsto hm hc
  exact (fderiv_comp_symm_eq_zero_iff (IsManifold.chart_mem_maximalAtlas p) hf
    (mem_chart_source _ p)).2 hm'.fderiv_eq_zero

omit [IsManifold (𝓡 n) ∞ M] in
/-- The ray of a vector in an adapted chart tends to the centre. -/
theorem IsAdaptedChart.tendsto_ray (h : IsAdaptedChart f p i e) (u : Coords n) :
    Tendsto (fun t : ℝ => e.symm (t • u)) (𝓝[>] 0) (𝓝 p) := by
  have hc : ContinuousAt (fun t : ℝ => e.symm (t • u)) 0 :=
    (e.continuousAt_symm (h.map_center ▸ e.map_source h.mem_source)).comp_of_eq
      (by fun_prop) (zero_smul ℝ u)
  simpa [← h.map_center, e.left_inv h.mem_source] using hc.tendsto.mono_left nhdsWithin_le_nhds

omit [IsManifold (𝓡 n) ∞ M] in
/-- Along a ray fixed or reversed by the linear field of an adapted chart the function rises or
falls. -/
theorem IsAdaptedChart.eventually_pos_mul_sub (h : IsAdaptedChart f p i e)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {σ : ℝ} {u : Coords n} (hu : u ≠ 0)
    (hσ : linField i u = σ • u) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < σ * (f (e.symm (t • u)) - f p) := by
  have h0 : (0 : Coords n) ∈ e.target := h.map_center ▸ e.map_source h.mem_source
  have hc : Continuous fun t : ℝ => t • u := by fun_prop
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), t • u ∈ e.target :=
    hc.continuousAt.eventually_mem (e.open_target.mem_nhds (by simpa using h0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hmem
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hsub : Icc 0 t ⊆ ball (0 : ℝ) δ := fun s hs => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ht.2
  have hd : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun s : ℝ => f (e.symm (s • u))) (fderiv ℝ (f ∘ e.symm) (s • u) u) s :=
    fun s hs => by
      have hd' := ((contDiffAt_comp_symm hf h.mem_atlas (hball s (hsub hs))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const u)
      simpa [comp_def] using hd'
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope _ _ ht.1
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    fun s hs => hd s (Ioo_subset_Icc_self hs)
  have hst := hball s (hsub (Ioo_subset_Icc_self hs))
  have hne : e.symm (s • u) ≠ p := fun heq => smul_ne_zero hs.1.ne' hu <| by
    rw [← e.right_inv hst, heq, h.map_center]
  have hpos := h.fderiv_pos _ (e.map_target hst) hne
  rw [e.right_inv hst, ← linFieldCLM_apply, map_smul, map_smul, linFieldCLM_apply, hσ, map_smul,
    smul_eq_mul, smul_eq_mul, hslope, zero_smul, ← h.map_center, e.left_inv h.mem_source] at hpos
  simp only [sub_zero] at hpos
  have h1 := mul_pos ht.1 ((pos_of_mul_pos_right hpos hs.1.le))
  field_simp [ht.1.ne'] at h1
  exact h1

omit [IsManifold (𝓡 n) ∞ M] in
/-- A local minimum has index zero. -/
theorem IsAdaptedChart.eq_zero_of_isLocalMin (h : IsAdaptedChart f p i e)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hm : IsLocalMin f p) : i = 0 := by
  by_contra hi
  have hn : 0 < n := (Nat.pos_of_ne_zero hi).trans_le h.le
  set u : Coords n := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu : u ≠ 0 := by simp [u]
  have hσ : linField i u = (-1 : ℝ) • u := by
    ext l
    by_cases hl : l = ⟨0, hn⟩
    · subst hl
      simp [linField_apply, u, morseSign, Nat.pos_of_ne_zero hi]
    · simp [linField_apply, u, hl]
  have ht := h.tendsto_ray u
  obtain ⟨t, ht1, ht2⟩ := ((h.eventually_pos_mul_sub hf hu hσ).and (ht.eventually hm)).exists
  linarith

omit [IsManifold (𝓡 n) ∞ M] in
/-- A local maximum has the largest index. -/
theorem IsAdaptedChart.eq_of_isLocalMax (h : IsAdaptedChart f p i e)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hm : IsLocalMax f p) : i = n := by
  by_contra hi
  have hlt : i < n := lt_of_le_of_ne h.le hi
  set u : Coords n := EuclideanSpace.single ⟨i, hlt⟩ 1
  have hu : u ≠ 0 := by simp [u]
  have hσ : linField i u = (1 : ℝ) • u := by
    ext l
    by_cases hl : l = ⟨i, hlt⟩
    · subst hl
      simp [linField_apply, u, morseSign]
    · simp [linField_apply, u, hl]
  have ht := h.tendsto_ray u
  obtain ⟨t, ht1, ht2⟩ := ((h.eventually_pos_mul_sub hf hu hσ).and (ht.eventually hm)).exists
  linarith

end Extremum

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {E : Ends 4 M}

namespace Ends.IsOrdered

variable {g : M → ℝ} {C : Set M} (hg : E.IsOrdered g)
include hg

/-- The values zero and one are not critical. -/
theorem not_isCriticalPoint_of_eq {y : M} (hy : g y = 0 ∨ g y = 1) :
    ¬IsCriticalPoint (𝓡 4) g y := fun hc => by
  obtain ⟨i, e, he⟩ := exists_isAdaptedChart hg.isMorse.isMorse hc
  rcases (by omega : i ≤ 1 ∨ i = 2 ∨ 3 ≤ i) with hi | rfl | hi
  · rcases hy with hy | hy <;> linarith [hg.low y i e he hi]
  · rcases hy with hy | hy <;> linarith [(hg.middle y e he).1, (hg.middle y e he).2]
  · rcases hy with hy | hy <;> linarith [hg.high y i e he hi]

/-- An ordered function is negative somewhere on each open and closed set that is not empty. -/
theorem exists_neg_mem (hC : IsClopen C) (hne : C.Nonempty) : ∃ y ∈ C, g y < 0 := by
  by_contra! hnn
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨p, ⟨hpC, hp⟩, hmin⟩ := ((hg.isMorse.isTame.isCompact_preimage_Icc
    hg.isMorse.isMorse.1.continuous 0 (g x₀)).inter_left hC.1).exists_isMinOn
    ⟨x₀, hx₀, hnn x₀ hx₀, le_rfl⟩ hg.isMorse.isMorse.1.continuous.continuousOn
  have hm : IsLocalMin g p := eventually_of_mem (hC.2.mem_nhds hpC) fun y hy => by
    by_cases hy' : g y ≤ g x₀
    · exact hmin ⟨hy, hnn y hy, hy'⟩
    · exact (hmin (a := x₀) ⟨hx₀, hnn x₀ hx₀, le_rfl⟩ : g p ≤ g x₀).trans (le_of_not_ge hy')
  have hpc := isCriticalPoint_of_isLocalExtr hg.isMorse.isMorse.1 (.inl hm)
  obtain ⟨i, e, he⟩ := exists_isAdaptedChart hg.isMorse.isMorse hpc
  have := hg.low p i e he (by simp [he.eq_zero_of_isLocalMin hg.isMorse.isMorse.1 hm])
  linarith [hnn p hpC]

/-- An ordered function exceeds one somewhere on each open and closed set that is not empty. -/
theorem exists_one_lt_mem (hC : IsClopen C) (hne : C.Nonempty) : ∃ y ∈ C, 1 < g y := by
  by_contra! hnn
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨p, ⟨hpC, hp⟩, hmax⟩ := ((hg.isMorse.isTame.isCompact_preimage_Icc
    hg.isMorse.isMorse.1.continuous (g x₀) 1).inter_left hC.1).exists_isMaxOn
    ⟨x₀, hx₀, le_rfl, hnn x₀ hx₀⟩ hg.isMorse.isMorse.1.continuous.continuousOn
  have hm : IsLocalMax g p := eventually_of_mem (hC.2.mem_nhds hpC) fun y hy => by
    by_cases hy' : g x₀ ≤ g y
    · exact hmax ⟨hy, hy', hnn y hy⟩
    · exact (le_of_not_ge hy').trans
        (hmax (a := x₀) ⟨hx₀, le_rfl, hnn x₀ hx₀⟩ : g x₀ ≤ g p)
  have hpc := isCriticalPoint_of_isLocalExtr hg.isMorse.isMorse.1 (.inr hm)
  obtain ⟨i, e, he⟩ := exists_isAdaptedChart hg.isMorse.isMorse hpc
  have := hg.high p i e he (by simp [he.eq_of_isLocalMax hg.isMorse.isMorse.1 hm])
  linarith [hnn p hpC]

/-- **Where a small birth keeps the function ordered**: a regular point at which the value is
below zero, zero, one or above one according to the index. -/
theorem exists_center (hC : IsClopen C) (hpc : IsPreconnected C) (hne : C.Nonempty) {j : ℕ}
    (hj : j ≤ 3) : ∃ y ∈ C, ¬IsCriticalPoint (𝓡 4) g y ∧ (j = 0 → g y < 0) ∧ (j = 1 → g y = 0) ∧
      (j = 2 → g y = 1) ∧ (j = 3 → 1 < g y) := by
  obtain ⟨a, haC, ha⟩ := hg.exists_neg_mem hC hne
  obtain ⟨b, hbC, hb⟩ := hg.exists_one_lt_mem hC hne
  have hivt := hpc.intermediate_value haC hbC hg.isMorse.isMorse.1.continuous.continuousOn
  have hcv := hg.isMorse.finite_setOf_isCriticalPoint.image g
  obtain ⟨w, hw, hwc⟩ : ∃ w ∈ Ioo (g a) 0, w ∉ g '' {x | IsCriticalPoint (𝓡 4) g x} :=
    ((Ioo_infinite ha).sdiff hcv).nonempty
  obtain ⟨w', hw', hw'c⟩ : ∃ w ∈ Ioo 1 (g b), w ∉ g '' {x | IsCriticalPoint (𝓡 4) g x} :=
    ((Ioo_infinite hb).sdiff hcv).nonempty
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · obtain ⟨y, hyC, rfl⟩ := hivt ⟨hw.1.le, by linarith [hw.2]⟩
    exact ⟨y, hyC, fun h => hwc ⟨y, h, rfl⟩, fun _ => hw.2, by omega, by omega, by omega⟩
  · obtain ⟨y, hyC, hy⟩ := hivt (show (0 : ℝ) ∈ Icc (g a) (g b) from ⟨ha.le, by linarith⟩)
    exact ⟨y, hyC, hg.not_isCriticalPoint_of_eq (.inl hy), by omega, fun _ => hy, by omega,
      by omega⟩
  · obtain ⟨y, hyC, hy⟩ := hivt (show (1 : ℝ) ∈ Icc (g a) (g b) from ⟨by linarith, hb.le⟩)
    exact ⟨y, hyC, hg.not_isCriticalPoint_of_eq (.inr hy), by omega, by omega, fun _ => hy,
      by omega⟩
  · obtain ⟨y, hyC, rfl⟩ := hivt ⟨by linarith [hw'.1], hw'.2.le⟩
    exact ⟨y, hyC, fun h => hw'c ⟨y, h, rfl⟩, by omega, by omega, by omega, fun _ => hw'.1⟩

end Ends.IsOrdered

variable [T2Space M] {G G' f f' g : M → ℝ} {j : ℕ} {a c : ℝ}
  {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)}

/-- **A birth moves to a regular point** of its component, at any small scale. -/
theorem IsBirth.exists_at_point (h : IsBirth f f' j a c ψ) (hf : E.IsMorse f) {y : M}
    (hy : y ∈ connectedComponent (ψ.symm 0)) (hreg : ¬IsCriticalPoint (𝓡 4) f y) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (f'' : M → ℝ) (a' : ℝ) (ψ' : OpenPartialHomeomorph M (BirthModel.Space 3)),
      IsBirth f f'' j a' (f y) ψ' ∧ a' ≤ ε ∧ ψ'.symm 0 = y ∧ E.AreMorseHomotopic f' f'' := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) M
  set S : Set M := {y | ∃ (f'' : M → ℝ) (a' c' : ℝ)
    (ψ' : OpenPartialHomeomorph M (BirthModel.Space 3)),
    IsBirth f f'' j a' c' ψ' ∧ ψ'.symm 0 = y ∧ E.AreMorseHomotopic f' f''} with hSdef
  set F := {x | IsCriticalPoint (𝓡 4) f x}
  have hF : F.Finite := hf.finite_setOf_isCriticalPoint
  set V := connectedComponent (ψ.symm 0) \ F
  have hfam : E.IsTameFamily fun _ : ℝ => f := .const hf.isMorse.1 hf.isTame
  have move : ∀ (e : OpenPartialHomeomorph M (BirthModel.Space 3)),
      e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M → ∀ w₀ w₁ : BirthModel.Space 3,
      segment ℝ w₀ w₁ ⊆ e.target ∩ e.symm ⁻¹' Fᶜ → e.symm w₀ ∈ S → ∀ δ > 0,
      ∃ (f'' : M → ℝ) (a' : ℝ) (ψ' : OpenPartialHomeomorph M (BirthModel.Space 3)),
        IsBirth f f'' j a' (f (e.symm w₁)) ψ' ∧ a' ≤ δ ∧ ψ'.symm 0 = e.symm w₁ ∧
          E.AreMorseHomotopic f' f'' := by
    intro e he w₀ w₁ hseg hw₀ δ hδ
    obtain ⟨f₁, a₁, c₁, ψ₁, h₁, hψ₁, hom₁⟩ := hw₀
    have hz : ∀ s ∈ Icc (0 : ℝ) 1, w₀ + s • (w₁ - w₀) ∈ segment ℝ w₀ w₁ := fun s hs => by
      rw [segment_eq_image']
      exact ⟨s, hs, rfl⟩
    obtain ⟨f₂, a₂, ψ₂, h₂, ha₂, hψ₂, hom₂⟩ := h₁.exists_transport hfam
      (fun _ _ => hf.isMorse) he (z := fun s => w₀ + s • (w₁ - w₀))
      (contDiff_const.add (contDiff_id.smul contDiff_const)) (fun s hs => (hseg (hz s hs)).1)
      (by simpa using hψ₁.symm) (fun s hs h0 => by
        obtain ⟨ht, hn⟩ := hseg (hz s hs)
        refine hn ((fderiv_comp_symm_eq_zero_iff he hf.isMorse.1 (e.map_target ht)).2 ?_)
        rw [e.right_inv ht]
        exact h0) hδ
    simp only [one_smul, add_sub_cancel] at h₂ hψ₂
    exact ⟨f₂, a₂, ψ₂, h₂, ha₂, hψ₂, hom₁.trans hom₂⟩
  have hopen : IsOpen Fᶜ := hF.isClosed.isOpen_compl
  have hVpc : IsPreconnected V := Manifold.isPreconnected_diff_finite (I := 𝓡 4)
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) isOpen_connectedComponent
    isPreconnected_connectedComponent (fun x _ => BoundarylessManifold.isInteriorPoint) hF
  have hp : ψ.symm 0 ∈ S :=
    ⟨f', a, c, ψ, h, rfl,
      .refl (h.areMorseHomotopic_contraction hf one_pos le_rfl).isMorse_left⟩
  have hpF : ψ.symm 0 ∉ F :=
    h.not_isCriticalPoint hf.isMorse.1 (ψ.map_target h.zero_mem_target)
  have hyS : y ∈ S := by
    refine hVpc.induction₂' (fun x x' => x ∈ S → x' ∈ S) (fun x hx => ?_)
      (fun x₁ x₂ x₃ _ _ _ h₁ h₂ h₁' => h₂ (h₁ h₁')) ⟨mem_connectedComponent, hpF⟩ ⟨hy, hreg⟩ hp
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) x
    set e := chartAt (EuclideanSpace ℝ (Fin 4)) x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hopen) (e x)
      ⟨e.map_source (mem_chart_source _ x), by
        rw [mem_preimage, e.left_inv (mem_chart_source _ x)]; exact hx.2⟩
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [e.open_source.mem_nhds (mem_chart_source _ x),
      (e.continuousAt (mem_chart_source _ x)).preimage_mem_nhds (ball_mem_nhds _ hr)] with x' hx'
      hxb
    have key : ∀ u ∈ e.source, ∀ v ∈ e.source, e u ∈ ball (e x) r → e v ∈ ball (e x) r →
        u ∈ S → v ∈ S := fun u hu v hv hub hvb huS => by
      obtain ⟨f₁, a₁, ψ₁, h₁, -, hψ₁, hom⟩ := move e he (e u) (e v)
        (((convex_ball _ _).segment_subset hub hvb).trans hball) (by rwa [e.left_inv hu]) 1 one_pos
      rw [e.left_inv hv] at h₁ hψ₁
      exact ⟨f₁, a₁, _, ψ₁, h₁, hψ₁, hom⟩
    exact ⟨key x (mem_chart_source _ x) x' hx' (mem_ball_self hr) hxb,
      key x' hx' x (mem_chart_source _ x) hxb (mem_ball_self hr)⟩
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) y
  have hey : e.symm (e y) = y := e.left_inv (mem_chart_source _ y)
  obtain ⟨f'', a', ψ', h', ha', hψ', hom⟩ := move e (IsManifold.chart_mem_maximalAtlas y)
    (e y) (e y)
    (by simpa [segment_same, hey, F] using And.intro (e.map_source (mem_chart_source _ y)) hreg)
    (by rwa [hey]) ε hε
  rw [hey] at h' hψ'
  exact ⟨f'', a', ψ', h', ha', hψ', hom⟩

/-- **A birth is carried along a path**, within its component. -/
theorem IsBirth.exists_of_areMorseHomotopic (h : IsBirth G G' j a c ψ) (hG : E.IsMorse G)
    (hGg : E.AreMorseHomotopic G g) :
    ∃ (g' : M → ℝ) (a' c' : ℝ) (ψ' : OpenPartialHomeomorph M (BirthModel.Space 3)),
      IsBirth g g' j a' c' ψ' ∧ ψ'.symm 0 ∈ connectedComponent (ψ.symm 0) ∧
        E.AreMorseHomotopic G' g' := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) M
  obtain ⟨H, hH, hm, h0, h1⟩ := hGg
  set C := connectedComponent (ψ.symm 0)
  set P : ℝ → Prop := fun s => ∃ (g' : M → ℝ) (a' c' : ℝ)
    (ψ' : OpenPartialHomeomorph M (BirthModel.Space 3)),
    IsBirth (H s) g' j a' c' ψ' ∧ ψ'.symm 0 ∈ C ∧ E.AreMorseHomotopic G' g'
  suffices P 1 by simpa [P, h1] using this
  refine isPreconnected_Icc.induction₂' (fun s s' => P s → P s') (fun s hs => ?_)
    (fun s₁ s₂ s₃ _ _ _ h₁ h₂ h₁' => h₂ (h₁ h₁')) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
    ⟨G', a, c, ψ, by rw [h0]; exact h, mem_connectedComponent,
      .refl (h.areMorseHomotopic_contraction hG one_pos le_rfl).isMorse_left⟩
  -- a regular point in the component
  obtain ⟨x, hxC, hx⟩ : ∃ x ∈ C, ¬IsCriticalPoint (𝓡 4) (H s) x := by
    set e := chartAt (EuclideanSpace ℝ (Fin 4)) (ψ.symm 0)
    have hN : e.target ∩ e.symm ⁻¹' C ∈ 𝓝 (e (ψ.symm 0)) :=
      (e.isOpen_inter_preimage_symm isOpen_connectedComponent).mem_nhds
        ⟨e.map_source (mem_chart_source _ _), by
          rw [mem_preimage, e.left_inv (mem_chart_source _ _)]; exact mem_connectedComponent⟩
    have hinf : (e.symm '' (e.target ∩ e.symm ⁻¹' C)).Infinite :=
      (infinite_of_mem_nhds _ hN).image (e.symm.injOn.mono inter_subset_left)
    obtain ⟨_, ⟨w, hw, rfl⟩, hx⟩ :=
      (hinf.sdiff (hH.isMorse (hm s hs)).finite_setOf_isCriticalPoint).nonempty
    exact ⟨_, hw.2, hx⟩
  have hev := ((Continuous.prodMk_left x).tendsto s).eventually (eventually_not_isCriticalPoint
    (F := H) (p := s) hH.contMDiff BoundarylessManifold.isInteriorPoint hx)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have key : ∀ u ∈ ball s r ∩ Icc 0 1, ∀ v ∈ ball s r ∩ Icc 0 1, P u → P v := by
    rintro u hu v hv ⟨g₀, a₀, c₀, ψ₀, h₀, hC₀, hom₀⟩
    obtain ⟨g₁, a₁, ψ₁, h₁, -, hψ₁, hom₁⟩ := h₀.exists_at_point (hH.isMorse (hm u hu.2))
      (y := x) ((connectedComponent_eq hC₀).symm ▸ hxC) (hball u hu.1) one_pos
    set γ : ℝ → ℝ := fun t => u + Real.smoothTransition t * (v - u)
    have hγ : ContDiff ℝ ∞ γ :=
      contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hγs : ∀ t, γ t ∈ ball s r ∩ Icc 0 1 := fun t => by
      refine ((convex_ball s r).inter (convex_Icc 0 1)).segment_subset hu hv ?_
      rw [segment_eq_image']
      exact ⟨_, ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, rfl⟩
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) x
    set e := chartAt (EuclideanSpace ℝ (Fin 4)) x
    have hex : e.symm (e x) = x := e.left_inv (mem_chart_source _ x)
    obtain ⟨g₂, a₂, ψ₂, h₂, -, hψ₂, hom₂⟩ := IsBirth.exists_transport (F := fun t => H (γ t))
      (hH.comp hγ) (fun t _ => hm _ (hγs t).2) (G' := g₁) (j := j) (a := a₁) (c := H u x) (ψ := ψ₁)
      (by simpa [γ] using h₁) he (z := fun _ => e x) contDiff_const
      (fun _ _ => e.map_source (mem_chart_source _ x)) (by rw [hex, hψ₁]) (fun t _ h0 => by
        exact hball _ (hγs t).1 ((fderiv_comp_symm_eq_zero_iff he (hH.contMDiff_apply _)
          (mem_chart_source _ x)).2 h0)) one_pos
    refine ⟨g₂, a₂, H v x, ψ₂, ?_, ?_, hom₀.trans (hom₁.trans hom₂)⟩
    · simpa [γ, hex] using h₂
    · rw [hψ₂, hex]; exact hxC
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hr), self_mem_nhdsWithin]
    with s' hs' hs'I
  exact ⟨key s ⟨mem_ball_self hr, hs⟩ s' ⟨hs', hs'I⟩,
    key s' ⟨hs', hs'I⟩ s ⟨mem_ball_self hr, hs⟩⟩

/-- **A birth gives an ordered step.**  A birth inserted in a tame Morse function is inserted, at
the level of its index, in an ordered function joined to it by a tame path of Morse functions, and
the two new functions are joined by such a path. -/
theorem IsBirth.exists_isOrderedStep (h : IsBirth G G' j a c ψ) (hG : E.IsMorse G)
    (hg : E.IsOrdered g) (hGg : E.AreMorseHomotopic G g) :
    ∃ g', E.IsOrderedStep g g' ∧ E.IsOrdered g' ∧ E.AreMorseHomotopic G' g' := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) M
  obtain ⟨g₁, a₁, c₁, ψ₁, h₁, hC₁, hom₁⟩ := h.exists_of_areMorseHomotopic hG hGg
  obtain ⟨y, hyC, hreg, hy0, hy1, hy2, hy3⟩ := hg.exists_center isClopen_connectedComponent
    isPreconnected_connectedComponent ⟨_, mem_connectedComponent (x := ψ.symm 0)⟩ h.le
  obtain ⟨ε, hε, hε1, hε0, hε3⟩ : ∃ ε > 0, ε ≤ 1 ∧ (j = 0 → ε ≤ -g y) ∧ (j = 3 → ε ≤ g y - 1) := by
    by_cases h0 : j = 0
    · exact ⟨min 1 (-g y), lt_min one_pos (neg_pos.2 (hy0 h0)), min_le_left _ _,
        fun _ => min_le_right _ _, by omega⟩
    by_cases h3 : j = 3
    · exact ⟨min 1 (g y - 1), lt_min one_pos (sub_pos.2 (hy3 h3)), min_le_left _ _, by omega,
        fun _ => min_le_right _ _⟩
    exact ⟨1, one_pos, le_rfl, fun e => absurd e h0, fun e => absurd e h3⟩
  obtain ⟨g', a', ψ', h', ha', -, hom⟩ := h₁.exists_at_point hg.isMorse (y := y)
    ((connectedComponent_eq hC₁).symm ▸ hyC) hreg hε
  have hG' := (hom₁.trans hom).symm.isMorse_left
  obtain ⟨-, hl⟩ := Ends.isOrdered_iff.1 hg
  have hpos := h'.scale_pos
  have hord : E.IsOrdered g' := Ends.isOrdered_iff.2 ⟨hG', fun x hx => by
    have hnew : ∀ u : ℝ, u = 1 ∨ u = -1 → x = ψ'.symm (BirthModel.axisPoint 3 u) →
        Manifold.morseIndexB (𝓡 4) g' x = (if u = 1 then j else j + 1) ∧
          g' x = g y - 2 / 3 * a' * u := fun u hu hxu => by
      subst hxu
      have hu2 : u ^ 2 = 1 := sq_eq_one_iff.2 hu
      obtain ⟨-, A, hA⟩ := h'.exists_chartHessian_eq hG'.isMorse.1 hu
      refine ⟨morseIndexB_eq_of_chartHessian (by have := h.le; split_ifs <;> omega) hA, ?_⟩
      rw [h'.eq_height _ (ψ'.map_target (h'.axisPoint_mem_target hu2)),
        ψ'.right_inv (h'.axisPoint_mem_target hu2), height_axisPoint _ hu2]
      ring
    rcases h'.eq_or_of_isCriticalPoint hG'.isMorse.1 hx with e | e | ⟨-, hev, -⟩
    · obtain ⟨hi, hv⟩ := hnew 1 (.inl rfl) e
      rw [if_pos rfl] at hi
      rw [hi, hv]
      refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · linarith [hy0 rfl]
        · linarith [hy1 rfl]
      · subst hj
        exact ⟨by linarith [hy2 rfl], by linarith [hy2 rfl]⟩
      · obtain rfl : j = 3 := le_antisymm h.le hj
        linarith [hy3 rfl, hε3 rfl]
    · obtain ⟨hi, hv⟩ := hnew (-1) (.inr rfl) e
      rw [if_neg (by norm_num)] at hi
      rw [hi, hv]
      refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
      · obtain rfl : j = 0 := by omega
        linarith [hy0 rfl, hε0 rfl]
      · obtain rfl : j = 1 := by omega
        exact ⟨by linarith [hy1 rfl], by linarith [hy1 rfl]⟩
      · rcases (by have := h.le; omega : j = 2 ∨ j = 3) with rfl | rfl
        · linarith [hy2 rfl]
        · linarith [hy3 rfl]
    · exact hl.congr_at hx hev⟩
  exact ⟨g', .inr ⟨hg, hord, j, a', g y, ψ', h'⟩, hord, hom₁.trans hom⟩

/-- **A rearrangement is joined** to the function by a tame path of Morse functions. -/
theorem Ends.IsRearrangement.areMorseHomotopic [SigmaCompactSpace M]
    (hr : E.IsRearrangement f g) (hf : E.IsMorse f) : E.AreMorseHomotopic f g := by
  obtain ⟨X, φ, N, hX, hN, -, hgo, hgX⟩ := hr
  obtain ⟨k, hk, hXk, hs, -⟩ := hgX.exists_strict_near hgo.isMorse hN.isLinearZero one_pos
  have leg : ∀ u, E.IsMorse u → E.IsGradient u X → E.AreMorseHomotopic u k := fun u hu huX => by
    obtain ⟨H, hH, h0, h1, hm⟩ := huX.exists_segment hXk hu hk hs
    exact ⟨H, hH, fun t _ => (hm t).1, h0, h1⟩
  exact (leg f hf hX).trans (leg g hgo.isMorse hgX).symm

end HandleCalculus
