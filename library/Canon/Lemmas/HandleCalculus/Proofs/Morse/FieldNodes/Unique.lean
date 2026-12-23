/-
Two nodes of one field on a four-manifold differ by moves.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.MoveCut
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Transition
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.TubeSystem

/-!
# The node of a field is unique up to moves

After an ambient move two nodes of a field have one cut.  Their boxes at each zero of index two
differ near the core by a change of coordinates with linear parts; after reflections these keep
the orientation, and then narrow tubes are isotopic in the level to rotated narrow tubes.

## Main results

* `HandleCalculus.Cerf.exists_track`: the isotopy of narrow tubes of two nodes with one cut.
* `HandleCalculus.Cerf.eqvGen_isKeptMove_of_boxes`: two nodes with one cut.
* `HandleCalculus.Cerf.eqvGen_isMove_of_isFieldNode`: any two nodes of one field.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology ComplexConjugate Real

namespace HandleCalculus.Cerf

/-- A map with a differentiable left inverse near a point is immersed there. -/
theorem injective_fderiv_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : F → E} {p : E}
    (hK : DifferentiableAt ℝ K (f p)) (hf : DifferentiableAt ℝ f p)
    (h : ∀ᶠ x in 𝓝 p, K (f x) = x) : Injective (fderiv ℝ f p) := by
  have e := ((hK.hasFDerivAt.comp p hf.hasFDerivAt).congr_of_eventuallyEq
    (h.mono fun x hx => hx.symm)).unique (hasFDerivAt_id p)
  exact fun u v huv => by
    have := congrArg (fderiv ℝ K (f p)) huv
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, e] at this

/-- A member of a family of maps of the cylinder read in the squashed and shrunk coordinate. -/
def trackMap (δ : ℝ) (G : ℝ × ℝ × ℂ → ℝ × ℂ) (u : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  ((G (u, p.1, δ • squash p.2)).1, unsquash (G (u, p.1, δ • squash p.2)).2)

theorem norm_smul_squash_lt {δ : ℝ} (hδ : 0 < δ) (w : ℂ) : ‖δ • squash w‖ < δ := by
  rw [norm_smul, Real.norm_of_nonneg hδ.le]
  exact mul_lt_of_lt_one_right hδ (norm_squash_lt_one w)

theorem shrinkDisc_eq_unsquash {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (w : ℂ) :
    shrinkDisc δ w = unsquash (δ • squash w) := by
  rw [← squash_shrinkDisc (pow_le_one₀ hδ.le hδ1) w, unsquash_squash]

variable {δ δ₀ : ℝ} {G : ℝ × ℝ × ℂ → ℝ × ℂ}

/-- The members read in the shrunk coordinate are smooth. -/
theorem contDiff_trackMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → ℝ}
    {P : E → ℝ × ℂ} (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hG : ∀ e, ∀ s w, ‖w‖ < δ₀ → ContDiffAt ℝ ∞ G (U e, s, w) ∧ ‖(G (U e, s, w)).2‖ < 1) :
    ContDiff ℝ ∞ fun e => trackMap δ G (U e) (P e) := contDiff_iff_contDiffAt.2 fun e => by
  obtain ⟨h1, h2⟩ := hG e (P e).1 (δ • squash (P e).2)
    ((norm_smul_squash_lt hδ _).trans_le hδ₀)
  have hin : ContDiff ℝ ∞ fun e => (U e, (P e).1, δ • squash (P e).2) :=
    hU.prodMk (hP.fst.prodMk ((contDiff_squash.comp hP.snd).const_smul δ))
  have hc := h1.comp e hin.contDiffAt
  exact hc.fst.prodMk (ContDiffAt.comp (g := unsquash) e (contDiffAt_unsquash h2) hc.snd)

/-- The members read in the shrunk coordinate are immersed. -/
theorem injective_fderiv_trackMap {u : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hG : ∀ s w, ‖w‖ < δ₀ → ContDiffAt ℝ ∞ G (u, s, w) ∧ ‖(G (u, s, w)).2‖ < 1 ∧
      Injective ((fderiv ℝ G (u, s, w)).comp (.inr ℝ ℝ (ℝ × ℂ)))) (p : ℝ × ℂ) :
    Injective (fderiv ℝ (trackMap δ G u) p) := by
  obtain ⟨h1, h2, h3⟩ := hG p.1 (δ • squash p.2) ((norm_smul_squash_lt hδ _).trans_le hδ₀)
  set inner : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, δ • squash q.2)
  set mid : ℝ × ℂ → ℝ × ℂ := fun q => G (u, q)
  set outer : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, unsquash q.2)
  have hsn : ∀ w, δ⁻¹ • δ • squash w = squash w := fun w => by
    rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  have hin : DifferentiableAt ℝ inner p :=
    (contDiff_fst.prodMk ((contDiff_squash.comp contDiff_snd).const_smul δ)).differentiable
      (n := (∞ : WithTop ℕ∞)) (by simp) p
  have hout : DifferentiableAt ℝ outer (mid (inner p)) :=
    ((contDiffAt_fst.prodMk ((contDiffAt_unsquash h2).comp _ contDiffAt_snd))).differentiableAt
      (n := (∞ : WithTop ℕ∞)) (by simp)
  have hmid : HasFDerivAt mid ((fderiv ℝ G (u, inner p)).comp (.inr ℝ ℝ (ℝ × ℂ))) (inner p) :=
    (h1.differentiableAt (by simp)).hasFDerivAt.comp (inner p)
      (hasFDerivAt_prodMk_right u (inner p))
  have i1 : Injective (fderiv ℝ inner p) := by
    refine injective_fderiv_of_leftInverse (K := fun q : ℝ × ℂ => (q.1, unsquash (δ⁻¹ • q.2))) ?_
      hin (Eventually.of_forall fun q => by simp only [inner, hsn, unsquash_squash])
    refine (contDiffAt_fst.prodMk (ContDiffAt.comp (g := unsquash) (inner p)
      (contDiffAt_unsquash ?_) (contDiffAt_snd.const_smul δ⁻¹))).differentiableAt
        (n := (∞ : WithTop ℕ∞)) (by simp)
    simp only [inner, hsn]
    exact norm_squash_lt_one _
  have i3 : Injective (fderiv ℝ outer (mid (inner p))) := by
    refine injective_fderiv_of_leftInverse (K := fun q : ℝ × ℂ => (q.1, squash q.2))
      ((contDiff_fst.prodMk (contDiff_squash.comp contDiff_snd)).differentiable
        (n := (∞ : WithTop ℕ∞)) (by simp) _) hout ?_
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h2] with q hq
    simp only [outer, squash_unsquash hq]
  have e : HasFDerivAt (trackMap δ G u) ((fderiv ℝ outer (mid (inner p))).comp
      (((fderiv ℝ G (u, inner p)).comp (.inr ℝ ℝ (ℝ × ℂ))).comp (fderiv ℝ inner p))) p :=
    HasFDerivAt.comp (g := outer) p hout.hasFDerivAt
      (HasFDerivAt.comp (g := mid) p hmid hin.hasFDerivAt)
  rw [e.fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact i3.comp (h3.comp i1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N N' : Node M}
  {f : M → ℝ}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes composed with members read in the shrunk coordinate are tubes. -/
theorem IsTubeSystem.track {n : ℕ} {S : Set M} {T : Fin n → ℝ × ℂ → M} (hT : IsTubeSystem S T)
    {u : ℝ} {Gs : Fin n → ℝ × ℝ × ℂ → ℝ × ℂ} (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hper : ∀ i v s a, Gs i (v, s + 2 * π, a) = Gs i (v, s, a) + (2 * π, 0))
    (hG : ∀ i, (∀ s w, ‖w‖ < δ₀ → ContDiffAt ℝ ∞ (Gs i) (u, s, w) ∧ ‖(Gs i (u, s, w)).2‖ < 1 ∧
        Injective ((fderiv ℝ (Gs i) (u, s, w)).comp (.inr ℝ ℝ (ℝ × ℂ)))) ∧
      ∀ s t w w', ‖w‖ < δ₀ → ‖w'‖ < δ₀ → (Gs i (u, s, w)).2 = (Gs i (u, t, w')).2 → ∀ j : ℤ,
        (Gs i (u, s, w)).1 - (Gs i (u, t, w')).1 = j * (2 * π) →
          w = w' ∧ ∃ l : ℤ, s - t = l * (2 * π)) :
    IsTubeSystem S fun i p => T i (trackMap δ (Gs i) u p) := by
  refine hT.comp (fun i => contDiff_trackMap (U := fun _ => u) contDiff_const contDiff_id hδ hδ₀
      fun _ s w hw => ⟨((hG i).1 s w hw).1, ((hG i).1 s w hw).2.1⟩)
    (fun i p => injective_fderiv_trackMap hδ hδ₀ (hG i).1 p) (fun i t w => ?_)
    fun i s t w w' h2 hk => ?_
  · refine ⟨?_, 1, ?_⟩ <;> simp [trackMap, hper]
  · obtain ⟨j, hj⟩ := hk
    have hn : ∀ w, ‖δ • squash w‖ < δ₀ := fun w => (norm_smul_squash_lt hδ w).trans_le hδ₀
    have hv : (Gs i (u, s, δ • squash w)).2 = (Gs i (u, t, δ • squash w')).2 := by
      have := congrArg squash h2
      simp only [trackMap] at this
      rwa [squash_unsquash ((hG i).1 s _ (hn w)).2.1,
        squash_unsquash ((hG i).1 t _ (hn w')).2.1] at this
    obtain ⟨e, hl⟩ := (hG i).2 s t _ _ (hn w) (hn w') hv j hj
    exact ⟨by simpa using congrArg unsquash (smul_right_injective ℂ hδ.ne' e), hl⟩

/-- The tubes of a node are the tubes of its boxes in its cut. -/
theorem IsFieldNode.tube_eq_sideTube (hN : IsFieldNode X φ N) {i : Fin N.count} {c : ℂ × ℂ → M}
    (hside : ∀ s w, ∃ t, φ t (c ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w)) :
    IsCrossedSide φ N.cut c ∧ N.tube i = sideTube φ N.cut c := by
  have key : ∀ s w, c ((Circle.exp s : ℂ), squash w) ∈ IsFlowCut.crossed φ N.cut ∧
      crossPoint φ N.cut (c ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w) := fun s w =>
    let ⟨t, ht⟩ := hside s w
    crossPoint_eq_of_flow_eq hN.isFlowCut hN.isFlow ht (hN.isTubeSystem.mem i (s, w))
  refine ⟨fun q h1 h2 => ?_, funext fun p => (key p.1 p.2).2.symm⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ :=
    ⟨_, Circle.exp_arg _⟩
  have := (key s (unsquash q.2)).1
  rwa [squash_unsquash h2, hs] at this

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes in a set in another numbering are tubes. -/
theorem IsTubeSystem.reindex {n m : ℕ} {S : Set M} {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem S T) (e : Fin n ≃ Fin m) : IsTubeSystem S fun i => T (e i) where
  contMDiff i := hT.contMDiff (e i)
  periodic i := hT.periodic (e i)
  mfderiv_injective i := hT.mfderiv_injective (e i)
  injective _ _ s t w w' h :=
    let ⟨h1, h2⟩ := hT.injective _ _ s t w w' h
    ⟨e.injective h1, h2⟩
  mem i p := hT.mem (e i) p

/-- A continuous real function which commutes with the period is onto. -/
theorem surjective_of_add_period {θ : ℝ → ℝ} (hc : Continuous θ)
    (h : ∀ s, θ (s + 2 * π) = θ s + 2 * π) : Surjective θ := fun y => by
  have hj : ∀ j : ℤ, θ (j * (2 * π)) = θ 0 + j * (2 * π) := by
    have hp : Function.Periodic (fun s => θ s - s) (2 * π) := fun s => by
      show θ (s + 2 * π) - (s + 2 * π) = θ s - s
      rw [h]
      ring
    intro j
    have := hp.int_mul j 0
    simp only [zero_add, sub_zero] at this
    linarith
  set l := ⌊(y - θ 0) / (2 * π)⌋
  have hπ := Real.two_pi_pos
  have h1 := (le_div_iff₀ hπ).1 (Int.floor_le ((y - θ 0) / (2 * π)))
  have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((y - θ 0) / (2 * π)))
  refine mem_range_of_exists_le_of_exists_ge hc ⟨l * (2 * π), ?_⟩ ⟨(l + 1 : ℤ) * (2 * π), ?_⟩
  · rw [hj]; linarith
  · rw [hj]; push_cast; linarith

/-- If the boxes of two nodes with one cut differ near the cores by germs which keep the
orientation, then narrow tubes of the first move in the level, with their cores on those of the
second, to rotated narrow tubes of the second. -/
theorem exists_track_of_germs (hN : IsFieldNode X φ N) (hN' : IsFieldNode X φ N')
    (hcut : N'.cut = N.cut) (e : Fin N.count ≃ Fin N'.count)
    {c : Fin N.count → ℂ × ℂ → M} {c' : Fin N'.count → ℂ × ℂ → M}
    (hc : ∀ i, IsFlowBox φ (c i)) (hc' : ∀ i, IsFlowBox φ (c' i))
    (hside : ∀ i s w, ∃ t, φ t (c i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w))
    (hside' : ∀ i s w, ∃ t, φ t (c' i ((Circle.exp s : ℂ), squash w)) = N'.tube i (s, w))
    {g : Fin N.count → ℂ × ℂ → ℂ × ℂ} {ρ : Fin N.count → ℝ} {a k b m : Fin N.count → ℂ}
    (H : ∀ i, IsLinearGerm (g i) (ρ i) (a i) (k i) (b i) (m i))
    (hg : ∀ i z, ‖z‖ < ρ i → g i z ∈ boxDomain ∧ c' (e i) (g i z) = c i z) :
    ∃ (δ : ℝ) (F : ℝ → Fin N.count → ℝ × ℂ → M), 0 < δ ∧ δ ≤ 1 ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
        fun q : ℝ × ℝ × ℂ => F q.1 i q.2) ∧
      (∀ u, IsTubeSystem N.level (F u)) ∧
      (∀ i p, F 0 i p = N.tube i (p.1, shrinkDisc δ p.2)) ∧
      (∀ i p, F 1 i p = N'.tube (e i) ((Complex.log (a i)).im + p.1, shrinkDisc δ p.2)) ∧
      ∀ u i s, ∃ t, F u i (t, 0) = N'.tube (e i) (s, 0) := by
  have hT := fun i => hN.tube_eq_sideTube (hside i)
  have hT' : ∀ j, IsCrossedSide φ N.cut (c' j) ∧ N'.tube j = sideTube φ N.cut (c' j) := fun j =>
    hcut ▸ hN'.tube_eq_sideTube (hside' j)
  choose δ₀ hδ₀ hδ₀1 hG hG1 hG0 using fun i => exists_transition hN.isFlowCut hN.isFlow (hc i)
    (hc' (e i)) (hT i).1 (hT' (e i)).1 (H i) (hg i)
  obtain ⟨δ, hδ, hδle, hδ1⟩ : ∃ δ, 0 < δ ∧ (∀ i, δ ≤ δ₀ i) ∧ δ ≤ 1 := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ ≤ δ₀ i :=
      eventually_all.2 fun i => nhdsWithin_le_nhds (Iic_mem_nhds (hδ₀ i))
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
    obtain ⟨δ, h1, h2, h3⟩ := (h1.and (h2.and
      (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ)))).exists
    exact ⟨δ, h3, h1, h2⟩
  set Gs := fun i => transition (g i) (ρ i) (a i) (k i) (b i) (m i)
  have hlev : N'.level = N.level := by simp only [Node.level, hcut]
  have hTe : IsTubeSystem N.level fun i p => N'.tube (e i) p :=
    hlev ▸ hN'.isTubeSystem.reindex e
  set χ := Real.smoothTransition
  have hχ : ∀ u, χ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hχ0 : χ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hχ1 : χ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  refine ⟨δ, fun u i p => N'.tube (e i) (trackMap δ (Gs i) (χ u) p), hδ, hδ1, fun i => ?_,
    fun u => hTe.track hδ le_rfl (fun i => IsLinearGerm.transition_add_period) fun i =>
      ⟨fun s w hw => (hG i _ (hχ u)).1 s w (hw.trans_le (hδle i)), fun s t w w' hw hw' =>
        (hG i _ (hχ u)).2 s t w w' (hw.trans_le (hδle i)) (hw'.trans_le (hδle i))⟩,
    fun i p => ?_, fun i p => ?_, fun u i s => ?_⟩
  · have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => trackMap δ (Gs i) (χ q.1) q.2 :=
      contDiff_trackMap (U := fun q : ℝ × ℝ × ℂ => χ q.1)
        (Real.smoothTransition.contDiff.comp contDiff_fst) contDiff_snd hδ (hδle i)
        fun q s w hw => ⟨((hG i _ (hχ q.1)).1 s w hw).1, ((hG i _ (hχ q.1)).1 s w hw).2.1⟩
    exact (hN'.isTubeSystem.contMDiff (e i)).comp (contMDiff_triple_of_contDiff hs)
  · show N'.tube (e i) (trackMap δ (Gs i) (χ 0) p) = N.tube i (p.1, shrinkDisc δ p.2)
    have hn : ‖δ • squash p.2‖ < δ₀ i := (norm_smul_squash_lt hδ _).trans_le (hδle i)
    rw [(hT i).2, (hT' (e i)).2]
    simp only [sideTube, boxSide, trackMap, hχ0]
    rw [squash_unsquash ((hG i 0 (left_mem_Icc.2 zero_le_one)).1 p.1 _ hn).2.1,
      squash_shrinkDisc (pow_le_one₀ hδ.le hδ1)]
    exact (hG0 i p.1 _ hn).symm
  · have h := hG1 i p.1 (δ • squash p.2)
    simp only [trackMap, hχ1, Gs, h, ← shrinkDisc_eq_unsquash hδ hδ1]
  · have hk := norm_smul_param (hχ u) (H i).norm_fst
    obtain ⟨t, ht⟩ := surjective_of_add_period
      (θ := fun t => (circleLog (a i) (((1 - χ u : ℝ) : ℂ) * k i) t).im)
      (Complex.continuous_im.comp (contDiff_iff_contDiffAt.2 fun t => contDiffAt_circleLog
        (S := fun t : ℝ => t) contDiffAt_const contDiffAt_id hk).continuous)
      (fun t => by simp [circleLog_add_period]) s
    refine ⟨t, ?_⟩
    simp only [trackMap, Gs, show squash (0 : ℂ) = 0 by simp [squash], smul_zero,
      (H i).transition_core, show unsquash (0 : ℂ) = 0 by simp [unsquash], ht]

/-- Conjugation or the identity turns the angle by a sign. -/
theorem exists_sign_of_conj {σ : ℂ ≃L[ℝ] ℂ} (h : (σ : ℂ → ℂ) = id ∨ (σ : ℂ → ℂ) = conj) :
    (∀ z, ‖σ z‖ = ‖z‖) ∧ (∀ z, σ (squash z) = squash (σ z)) ∧
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s : ℝ, σ (Circle.exp s : ℂ) = (Circle.exp (ε * s) : ℂ) := by
  have hn : ∀ z, ‖σ z‖ = ‖z‖ := fun z => by
    rcases h with h | h <;> simp [show σ z = _ from congrFun h z]
  refine ⟨hn, fun z => by rw [squash, squash, hn, map_smul], ?_⟩
  rcases h with h | h
  · exact ⟨1, .inl rfl, fun s => by rw [one_mul]; exact congrFun h _⟩
  · refine ⟨-1, .inr rfl, fun s => ?_⟩
    rw [show σ _ = _ from congrFun h (Circle.exp s : ℂ), neg_one_mul, Circle.exp_neg,
      Circle.coe_inv_eq_conj]

/-- Narrow tubes of a node, read with reflections, move in the level to rotated narrow tubes of
another node with the same cut, the cores staying on those of the second node. -/
theorem exists_track (hN : IsFieldNode X φ N) (hN' : IsFieldNode X φ N')
    (hcut : N'.cut = N.cut) :
    ∃ (e : Fin N.count ≃ Fin N'.count) (ε θ : Fin N.count → ℝ) (τ : Fin N.count → ℂ → ℂ) (δ : ℝ)
      (F : ℝ → Fin N.count → ℝ × ℂ → M),
      (∀ i, (ε i = 1 ∨ ε i = -1) ∧ (τ i = id ∨ τ i = starRingEnd ℂ)) ∧
      IsTubeSystem N.level (fun i p => N.tube i (ε i * p.1, τ i p.2)) ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
        fun q : ℝ × ℝ × ℂ => F q.1 i q.2) ∧
      (∀ u, IsTubeSystem N.level (F u)) ∧
      (∀ i p, F 0 i p = N.tube i (ε i * p.1, τ i (shrinkDisc δ p.2))) ∧
      (∀ i p, F 1 i p = N'.tube (e i) (θ i + p.1, shrinkDisc δ p.2)) ∧
      ∀ u i s, ∃ t, F u i (t, 0) = N'.tube (e i) (s, 0) := by
  obtain ⟨c, hc, hdis, hcen, hside⟩ := hN.exists_boxes
  obtain ⟨c', hc', hdis', hcen', hside'⟩ := hN'.exists_boxes
  have hzero : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  choose e he using fun i : Fin N.count => (hcen' (c i 0)).1 ((hcen _).2 ⟨i, rfl⟩)
  have hbij : Bijective e := by
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · by_contra hne
      exact disjoint_left.1 (hdis hne) (mem_image_of_mem _ hzero)
        ⟨0, hzero, by rw [← he j, ← hij, he i]⟩
    · obtain ⟨i, hi⟩ := (hcen (c' j 0)).1 ((hcen' _).2 ⟨j, rfl⟩)
      refine ⟨i, ?_⟩
      by_contra hne
      exact disjoint_left.1 (hdis' hne) (mem_image_of_mem _ hzero)
        ⟨0, hzero, by rw [he i, hi]⟩
  choose g A B ρ hρ hρ1 hA hB hg hgA hgB using fun i =>
    exists_axis_linear (hc i) (hc' (e i)) (he i).symm
  choose σ hσ a k ha hk hAform using fun i => exists_conj_form (A i) (hA i)
  choose τ hτ b m hb hm hBform using fun i => exists_conj_form (B i) (hB i)
  choose hσn hσq ε hε hσε using fun i => exists_sign_of_conj (hσ i)
  choose hτn hτq η hη hτη using fun i => exists_sign_of_conj (hτ i)
  -- the node in the reflected coordinates
  set T : Fin N.count → ℝ × ℂ → M := fun i p => N.tube i (ε i * p.1, τ i p.2)
  have hGs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => (ε i * p.1, τ i p.2) := fun i =>
    (contDiff_const.mul contDiff_fst).prodMk ((τ i).contDiff.comp contDiff_snd)
  have hTs : IsTubeSystem N.level T := by
    refine hN.isTubeSystem.comp hGs (fun i p => ?_) (fun i t w => ⟨rfl, ?_⟩)
      fun i s t w w' h2 hk => ?_
    · refine injective_fderiv_of_leftInverse (K := fun q : ℝ × ℂ => (ε i * q.1, (τ i).symm q.2))
        ((contDiff_const.mul contDiff_fst).prodMk ((τ i).symm.contDiff.comp
          contDiff_snd) |>.differentiable (n := (∞ : WithTop ℕ∞)) (by simp) _)
        ((hGs i).differentiable (by simp) p) (Eventually.of_forall fun q => ?_)
      rcases hε i with h | h <;> simp [h]
    · rcases hε i with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]; ring⟩
    · obtain ⟨j, hj⟩ := hk
      refine ⟨(τ i).injective h2, ?_⟩
      rcases hε i with h | h
      · exact ⟨j, by simpa [h] using hj⟩
      · exact ⟨-j, by simp [h] at hj; push_cast; linarith⟩
  set L : Fin N.count → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := fun i => (σ i).prodCongr (τ i)
  have hLn : ∀ i p, ‖L i p‖ = ‖p‖ := fun i p => by simp [L, Prod.norm_def, hσn, hτn]
  have hLd : ∀ i, ∀ p ∈ boxDomain, L i p ∈ (boxDomain : Set (ℂ × ℂ)) := fun i p hp =>
    ⟨(hσn i p.1).trans_lt hp.1, (hτn i p.2).trans_lt hp.2⟩
  set cs : Fin N.count → ℂ × ℂ → M := fun i p => c i (L i p)
  have hcs : ∀ i, IsFlowBox φ (cs i) := fun i =>
    isFlowBox_precomp (hc i) (L i) (hLd i) fun t p =>
      Prod.ext ((σ i).map_smul _ _).symm ((τ i).map_smul _ _).symm
  have hsides : ∀ i s w, ∃ t, φ t (cs i ((Circle.exp s : ℂ), squash w)) = T i (s, w) := by
    intro i s w
    obtain ⟨t, ht⟩ := hside i (ε i * s) (τ i w)
    refine ⟨t, ?_⟩
    show φ t (c i (σ i (Circle.exp s : ℂ), τ i (squash w))) = _
    rw [hσε, hτq, ht]
  have hNs : IsFieldNode X φ (N.withTube T) :=
    ⟨hN.contMDiff_field, hN.isFlow, hN.isLinearZero, hN.isFlowCut, hN.neg_iff, hN.noConnection,
      hTs, cs, hcs, fun i j hij => (hdis hij).mono
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨L i p, hLd i p hp, rfl⟩)
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨L j p, hLd j p hp, rfl⟩),
      fun p => (hcen p).trans (exists_congr fun i => by simp [cs]), hsides⟩
  have hgerm : ∀ i, IsLinearGerm (fun z => g i (L i z)) (ρ i) (a i) (k i) (b i) (m i) := by
    intro i
    have hLz : ∀ z, ‖z‖ < ρ i → ‖L i z‖ < ρ i := fun z hz => by rwa [hLn]
    refine ⟨hρ i, hρ1 i, ha i, hb i, hk i, hm i,
      fun z hz => (hg i _ (hLz z hz)).2.2.2.comp z (L i).contDiff.contDiffAt, fun x hx => ?_,
      fun x v w hx => ?_⟩
    · show g i (σ i x, τ i 0) = _
      rw [map_zero, hgA i _ (by rwa [hσn]), hAform]
    · have hd : HasFDerivAt (fun z => g i (L i z))
          ((fderiv ℝ (g i) (L i (x, 0))).comp (L i : (ℂ × ℂ) →L[ℝ] ℂ × ℂ)) (x, 0) :=
        ((hg i _ (hLz _ (by simpa [Prod.norm_def] using hx))).2.2.2.differentiableAt
          (by simp)).hasFDerivAt.comp _ (L i).hasFDerivAt
      rw [hd.fderiv]
      show (fderiv ℝ (g i) (σ i x, τ i 0) (σ i v, τ i w)).2 = _
      rw [map_zero, hgB i _ _ _ (by rwa [hσn]), hBform]
  obtain ⟨δ, F, hδ, hδ1, hFs, hF, hF0, hF1, hFc⟩ := exists_track_of_germs hNs hN' hcut
    (Equiv.ofBijective e hbij) hcs hc' hsides hside' (g := fun i z => g i (L i z)) (ρ := ρ)
    (a := a) (k := k) (b := b) (m := m) hgerm
    fun (i : Fin N.count) z hz =>
      ⟨(hg i _ (by rwa [hLn])).2.1, (hg i _ (by rwa [hLn])).2.2.1⟩
  exact ⟨Equiv.ofBijective e hbij, ε, fun i => (Complex.log (a i)).im, fun i => τ i, δ, F,
    fun i => ⟨hε i, hτ i⟩, hTs, hδ, hδ1, hFs, hF, hF0, hF1, hFc⟩

/-- Two nodes with one cut are joined by moves which are no births. -/
theorem eqvGen_isKeptMove_of_boxes (hN : IsFieldNode X φ N) (hN' : IsFieldNode X φ N')
    (hcut : N'.cut = N.cut) : Relation.EqvGen Node.IsKeptMove N N' := by
  obtain ⟨e, ε, θ, τ, δ, F, hετ, hTs, hδ, hδ1, hFs, hF, hF0, hF1, -⟩ := exists_track hN hN' hcut
  set N₁ : Node M := N.withTube fun i p => N.tube i (ε i * p.1, τ i p.2)
  have hreg₁ : N₁.IsRegular := hN.isRegular.withTube hTs
  have hrep₁ : N.IsKeptMove N₁ := ⟨hN.isRegular, hreg₁, .inr (.inr (.inl ⟨rfl, rfl, Equiv.refl _,
    fun i => ⟨0, ε i, τ i, (hετ i).1, (hετ i).2, fun s w => by simp only [zero_add]; rfl⟩⟩))⟩
  have hm := Node.isKeptMove_shrink hreg₁ hδ hδ1
  have hm' := Node.isKeptMove_shrink hN'.isRegular hδ hδ1
  set N₂ : Node M := (N₁.shrink δ).withTube (F 1)
  have hreg₂ : N₂.IsRegular := hm.2.1.withTube (hF 1)
  have hiso : (N₁.shrink δ).IsTubeIsotopy N₂ :=
    ⟨rfl, rfl, Equiv.refl _, F, hFs, hF, funext fun i => funext (hF0 i), fun i => rfl⟩
  have hrep : N₂.IsReparam (N'.shrink δ) := by
    refine ⟨congrArg (fun h : M → ℝ => {x | h x < 0}) hcut,
      congrArg (fun h : M → ℝ => {x | h x = 0}) hcut, e,
      fun i => ⟨-θ i, 1, id, .inl rfl, .inl rfl, fun s w => ?_⟩⟩
    refine ((hF1 i (-θ i + 1 * s, w)).trans ?_).symm
    simp only [one_mul, add_neg_cancel_left]
    rfl
  exact .trans _ _ _ (.rel _ _ hrep₁) (.trans _ _ _ (.rel _ _ hm) (.trans _ _ _
    (.rel _ _ ⟨hm.2.1, hreg₂, .inr (.inl hiso)⟩) (.trans _ _ _
      (.rel _ _ ⟨hreg₂, hm'.2.1, .inr (.inr (.inl hrep))⟩) (.symm _ _ (.rel _ _ hm')))))

variable [T2Space M] [CompactSpace M]

/-- Any two nodes of one pseudo-gradient are joined by moves. -/
theorem eqvGen_isMove_of_isFieldNode (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 4) f)
    (hN : IsFieldNode X φ N) (hN' : IsFieldNode X φ N') :
    Relation.EqvGen Node.IsMove N N' := by
  have hz : ∀ p, X p = 0 → (N'.cut p < 0 ↔ N.cut p < 0) := fun p hp =>
    let ⟨i, hi⟩ := hN.isLinearZero p hp
    (hN'.neg_iff p i hi).trans (hN.neg_iff p i hi).symm
  exact .trans _ _ _ (.rel _ _ (Node.isMove_recut hX hf hN hN'.isFlowCut hz))
    (Node.eqvGen_isMove_of_isKeptMove
      (eqvGen_isKeptMove_of_boxes (hN.recut hf hX hN'.isFlowCut hz) hN' rfl))

end HandleCalculus.Cerf

end
