/-
A bend keeps the Spin^c class of a generator.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.BallChangeExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.FieldIndependence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.BendCompatible
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.FlatField

/-!
# The class of a generator through a bend

Let a bend be inserted in a chart off the circles, the base point and so the points of a
generator.  For a compatible field whose function is flat in the chart the trajectories of these
points miss the ball of radius `128`, and their balls may be chosen off it.  The field with the
bend inserted agrees with it there and has one more trajectory between its zeros, through the
centre of the chart, inside that ball.  So one field without zeros serves both: the generator
with the centre added has the class of the generator (Ozsváth and Szabó, Section 10).

## Main results

* `FloerAnalysis.SpinClass.isGeneratorSpinClass_bend`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer.IsGeneratorSpinClass Canon Canon.BirthModel
  FloerAnalysis.BendLevel

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The new trajectory.**  A field which reads in the chart as that of the bend has a
trajectory through the centre which stays in the ball of radius `1`. -/
theorem exists_curve_centre {ψ : OpenPartialHomeomorph M Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hball : closedBall (0 : Space) 46 ⊆ ψ.target)
    {Y : ∀ q : M, TangentSpace (𝓡 3) q}
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 3) M))
    (hread : ∀ y ∈ closedBall (0 : Space) 46,
      (mfderiv (𝓡 3) (𝓡 3) ψ (ψ.symm y) (Y (ψ.symm y)) : Space) = climb y) :
    ∃ γ : ℝ → M, IsMIntegralCurve γ Y ∧ γ 0 = ψ.symm 0 ∧
      range γ ⊆ ψ.symm '' closedBall (0 : Space) 1 := by
  obtain ⟨Θ, -, hΘ0, hint, -, -⟩ := SpinClass.exists_flow hY
  set p := planeCurve 1 1 (-1) 0
  have hp : ∀ t, ‖p t‖ ≤ 1 ∧ HasDerivAt p ((1 : ℝ) • climb (p t)) t := fun t => by
    obtain ⟨h0, h1, h2⟩ :=
      planeCurve_apply (σ := 1) (show (1 : Fin 3) ≠ 0 by decide) (-1) 0 t
    refine ⟨?_, hasDerivAt_planeCurve (.inl ⟨rfl, rfl⟩) (by linarith [Real.exp_pos t])⟩
    have he := Real.exp_pos t
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      h0, h1, h2 2 (by decide) (by decide)]
    simp only [Real.norm_eq_abs, sq_abs, zero_mul, one_mul, zero_pow two_ne_zero, add_zero]
    rw [div_pow, div_le_one (by nlinarith)]
    nlinarith
  have hp0 : p 0 = 0 := by
    ext j
    fin_cases j <;> simp [p, planeCurve]
  refine ⟨fun t => Θ t (ψ.symm 0), hint _, hΘ0 _, ?_⟩
  rintro - ⟨t, rfl⟩
  refine ⟨p t, mem_closedBall_zero_iff.2 (hp t).1, ?_⟩
  have key := fun a b (hab : a ≤ b) => eq_symm_of_model hψ hball hY (σ := 1)
    (fun y hy => (hread y hy).trans (one_smul ℝ _).symm) (hint (ψ.symm 0)) (a := a) (b := b) hab
    (p := p) fun s _ => ⟨(hp s).1.trans (by norm_num), (hp s).2⟩
  rcases le_total 0 t with h | h
  · exact ((key 0 t h).1 (by rw [hΘ0, hp0])).symm
  · exact ((key t 0 h).2 (by rw [hΘ0, hp0])).symm

variable {g g' : ℕ} {U V : Set M} {α β : Fin g → Circle → M} {α' β' : Fin g' → Circle → M}
  {ψ : OpenPartialHomeomorph M Space}

/-- **A bend keeps the class.**  For a bend in a chart off the circles and the base point, the
tuple of a generator with the centre of the chart added has the class of the generator. -/
theorem isGeneratorSpinClass_bend {fr : Fin 3 → (q : M) → TangentSpace (𝓡 3) q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ fr univ)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hball : closedBall (0 : Space) 128 ⊆ ψ.target)
    (hin : ∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0))
    (hout : ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U))
    (hαc : ∀ i, Continuous (α i)) (hβc : ∀ j, Continuous (β j))
    (hαψ : ∀ i, Disjoint ψ.source (range (α i))) (hβψ : ∀ j, Disjoint ψ.source (range (β j)))
    {z : M} (hz : z ∈ closure U ∩ Uᶜ) (hzψ : z ∉ ψ.source) (hzα : ∀ i, z ∉ range (α i))
    (hzβ : ∀ j, z ∉ range (β j)) {x : Fin g → M} (σ τ : Equiv.Perm (Fin g))
    (hxα : ∀ k, x k ∈ range (α (σ k))) (hxβ : ∀ k, x k ∈ range (β (τ k)))
    (e e' e'' : Fin g' ≃ Option (Fin g))
    (hα' : ∀ k, range (α' k) =
      (e k).elim (ψ.symm '' range (ovalLoop 1 1)) fun i => range (α i))
    (hβ' : ∀ k, range (β' k) =
      (e' k).elim (ψ.symm '' range (ovalLoop (-1) 2)) fun j => range (β j))
    {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : HeegaardFloer.IsGeneratorSpinClass (closure U) Uᶜ α β z x s) :
    HeegaardFloer.IsGeneratorSpinClass (closure V) Vᶜ α' β' z
      (fun k => (e'' k).elim (ψ.symm 0) x) s := by
  have hH : closure U ∪ Uᶜ = univ :=
    eq_univ_of_subset (union_subset_union_left _ subset_closure) (union_compl_self U)
  obtain ⟨w₀, hw₀, -⟩ := id hs
  obtain ⟨δ, hδ, hδsub⟩ :=
    (isCompact_closedBall (0 : Space) 128).exists_cthickening_subset_open ψ.open_target hball
  rw [cthickening_closedBall hδ.le (by norm_num)] at hδsub
  set S := (⋃ i, range (α i)) ∪ (⋃ j, range (β j)) ∪ insert z (range x)
  have hS : IsClosed S :=
    ((isClosed_iUnion_of_finite fun i => (isCompact_range (hαc i)).isClosed).union
      (isClosed_iUnion_of_finite fun j => (isCompact_range (hβc j)).isClosed)).union
      ((finite_range x).insert z).isClosed
  have hSψ : Disjoint S ψ.source := by
    simp only [S, disjoint_union_left, disjoint_iUnion_left, disjoint_insert_left]
    refine ⟨⟨fun i => (hαψ i).symm, fun j => (hβψ j).symm⟩, hzψ, disjoint_left.2 ?_⟩
    rintro - ⟨k, rfl⟩ hk
    exact disjoint_left.1 (hαψ (σ k)) hk (hxα k)
  obtain ⟨w, f, c, a, ha, hw, hf, hinc, hlev, hflat, hmeet⟩ :=
    exists_flat_compatibleField hw₀ hψ (r := δ + 128) (by linarith) hδsub
      (fun q hq => (hin q hq).1) hS hSψ
      (fun i => subset_union_of_subset_left (subset_union_of_subset_left
        (subset_iUnion (fun i => range (α i)) i) _) _)
      fun j => subset_union_of_subset_left (subset_union_of_subset_right
        (subset_iUnion (fun j => range (β j)) j) _) _
  have hlevel : ∀ q ∈ closure U ∩ Uᶜ, f q = c := fun q hq =>
    le_antisymm ((hlev q).2.1 hq.1) (not_lt.1 fun h => hq.2 ((hlev q).1.2 h))
  have hpts : ∀ q ∈ insert z (range x), f q = c ∧ w q ≠ 0 := by
    obtain ⟨-, a₀, b₀, za, zb, -, -, hza, hzb, -, -, -, -, hZ, -, -, -, -, hα, -⟩ := hw
    have hne : ∀ q ∈ closure U ∩ Uᶜ, w q ≠ 0 := fun q hq h0 =>
      ((hZ q).1 h0).elim (fun h => (hza h).2 hq.2) fun h => (hzb h).2 hq.1
    intro q hq
    have hqU : q ∈ closure U ∩ Uᶜ := by
      rcases hq with rfl | ⟨k, rfl⟩
      exacts [hz, ((hα (σ k)).le (hxα k)).1]
    exact ⟨hlevel q hqU, hne q hqU⟩
  set D := ψ.symm '' closedBall (0 : Space) 128
  have hD : IsCompact D :=
    (isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hball)
  have hDγ : ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ insert z (range x) →
      Disjoint (closure (range γ)) D := by
    intro γ hγ hγ0
    refine disjoint_left.2 fun q hq hqD => ?_
    obtain ⟨y, hy, rfl⟩ := hqD
    obtain ⟨-, hO, t, rfl⟩ := mem_closure_iff.1 hq _
      (ψ.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hδsub))
      ⟨y, closedBall_subset_ball (by linarith) hy, rfl⟩
    obtain ⟨r, hr, hrS⟩ := hmeet (γ ∘ fun u => u + t) (hγ.comp_add t)
      (by simpa using image_mono ball_subset_closedBall hO)
    obtain ⟨hfc, hne⟩ := hpts _ hγ0
    have hinj := (strictMono_comp (hf.mdifferentiable (by simp)) hinc hγ fun u hu =>
      hne (by rw [eq_const_of_zero hw.1 hγ hu 0]; exact hu)).injective
    have h0 : r + t = 0 := hinj (a₁ := r + t) (a₂ := 0) (hr.trans hfc.symm)
    exact hrS (by rw [comp_apply, h0]; exact Or.inr hγ0)
  obtain ⟨v, hv, B₀, B, γ₀, γ, hB₀, hB, hd₀, hd, hγ₀, hγ, hvw, hB₀D, hBD⟩ :=
    exists_isBallChange_disjoint hw hH σ τ hxα hxβ hz hzα hzβ hD hDγ
  -- the class of the flat field is the given one
  have hvs : Manifold.VectorFieldClass.mk v hv = s :=
    isGeneratorSpinClass_unique he hH hαc hβc σ τ hxα hxβ hz hzα hzβ
      (SpinBalls.isGeneratorSpinClass_iff.2
        ⟨w, hw, v, hv, ⟨B₀, B, γ₀, γ, hB₀, hB, hd₀, hd, hγ₀, hγ, hvw⟩, rfl⟩) hs
  obtain ⟨Y, hY, hYw, hread⟩ := exists_isCompatibleField_bend hw hψ hball hin hout ha hf hinc hlev
    (fun y hy => hflat y (closedBall_subset_closedBall (by linarith) hy))
    (fun η hη hη0 => hmeet η hη
      (image_mono (closedBall_subset_closedBall (by linarith)) hη0))
    (fun i => subset_union_of_subset_left (subset_union_of_subset_left
      (subset_iUnion (fun i => range (α i)) i) _) _)
    (fun j => subset_union_of_subset_left (subset_union_of_subset_right
      (subset_iUnion (fun j => range (β j)) j) _) _) e e' hα' hβ'
  have hYD : ∀ q ∉ D, Y q = w q := fun q hq =>
    hYw q fun h => hq (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  have hcurve : ∀ {η : ℝ → M} {C : Set M}, IsMIntegralCurve η w → Disjoint C D →
      closure (range η) ⊆ interior C → IsMIntegralCurve η Y := fun {η C} hη hCD hsub t =>
    (hη t).congr_mfderiv (by
      rw [hYD _ (disjoint_left.1 hCD
        (interior_subset (hsub (subset_closure (mem_range_self t)))))])
  obtain ⟨η, hη, hη0, hηr⟩ := exists_curve_centre hψ
    ((closedBall_subset_closedBall (by norm_num)).trans hball) hY.1 hread
  have hηD : closure (range η) ⊆ interior D := by
    refine (closure_minimal hηr ?_).trans ((image_mono (closedBall_subset_ball
      (show (1 : ℝ) < 128 by norm_num))).trans (interior_maximal (image_mono ball_subset_closedBall)
        (ψ.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hball))))
    exact ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hball))).isClosed
  refine SpinBalls.isGeneratorSpinClass_iff.2 ⟨Y, hY, v, hv,
    ⟨B₀, fun k => (e'' k).elim D B, γ₀, fun k => (e'' k).elim η γ, hB₀, fun k => ?_, fun k => ?_,
      fun k l hkl => ?_, ⟨hcurve hγ₀.1 hB₀D hγ₀.2.2, hγ₀.2.1, hγ₀.2.2⟩, fun k => ?_,
      fun q hq => ?_⟩, hvs⟩
  · dsimp only
    cases e'' k with
    | none => exact ⟨ψ, hψ, 0, 128, by norm_num, hball, rfl⟩
    | some i => exact hB i
  · dsimp only
    cases e'' k with
    | none => exact hB₀D
    | some i => exact hd₀ i
  · have hne : e'' k ≠ e'' l := e''.injective.ne hkl
    show Disjoint ((e'' k).elim D B) ((e'' l).elim D B)
    revert hne
    cases e'' k <;> cases e'' l <;> intro hne
    exacts [absurd rfl hne, (hBD _).symm, hBD _, hd fun h => hne (congrArg some h)]
  · dsimp only
    cases e'' k with
    | none => exact ⟨hη, hη0, hηD⟩
    | some i => exact ⟨hcurve (hγ i).1 (hBD i) (hγ i).2.2, (hγ i).2.1, (hγ i).2.2⟩
  · simp only [mem_union, mem_iUnion, not_or, not_exists] at hq
    have hqD : q ∉ D := by simpa using hq.2 (e''.symm none)
    rw [hYD q hqD]
    refine hvw q ?_
    simp only [mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨hq.1, fun i => by simpa using hq.2 (e''.symm (some i))⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
