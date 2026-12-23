/-
The rectangles near one as a function of a coordinate, and the sign along them.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.BorderSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Space
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying

/-!
# The readings as a function of a coordinate

Where the height column and an equation frame the linearisation at a reading, the readings of the
nearby rectangles are a differentiable function of the value of the coordinate.  So the coordinate
is injective near the rectangle, and along it the border keeps framing with one sign.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_inverse`: the function.
* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_nhds_injOn`: injectivity.
* `FloerTheory.RectangleSigns.IsRectangleSpace.eventually_sign_eq`: constancy of the sign.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A border by the height column and one equation frames only Fredholm operators. -/
theorem isFredholm_of_isFraming_coordinateBorder {W E : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ × W →L[ℝ] E} {α : ℝ} {g : W →L[ℝ] ℝ}
    (h : (coordinateBorder D α g).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W)) :
    (D.comp (ContinuousLinearMap.inr ℝ ℝ W)).IsFredholm := by
  have hb := (isFraming_coordinateBorder_iff D).1 h
  refine Orientation.isFredholm_of_bordered (e := fun _ : Fin 1 => D (1, 0))
    (ℓ := fun _ : Fin 1 => g) (M := Matrix.of fun _ _ => α) ⟨fun x x' hxx => ?_, fun f => ?_⟩
  · simp only [Orientation.bordered_apply, Prod.mk.injEq, Fin.sum_univ_one] at hxx
    have e := hb.1 (a₁ := (x.2 0, x.1)) (a₂ := (x'.2 0, x'.1)) (Prod.ext
      (by simpa [apply_height_add D (x.2 0), apply_height_add D (x'.2 0)] using hxx.1)
      (by simpa [Matrix.mulVec, dotProduct, add_comm] using congrFun hxx.2 0))
    exact Prod.ext (congrArg Prod.snd e :) (funext fun i => by
      rw [Subsingleton.elim i 0]; exact (congrArg Prod.fst e :))
  · obtain ⟨⟨t, w⟩, he⟩ := hb.2 (f.1, f.2 0)
    refine ⟨(w, fun _ => t), ?_⟩
    rw [Orientation.bordered_apply]
    refine Prod.ext ?_ (funext fun i => ?_)
    · simpa [apply_height_add D t] using congrArg Prod.fst he
    · rw [Subsingleton.elim i 0]
      simpa [Matrix.mulVec, dotProduct, add_comm] using congrArg Prod.snd he

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {h : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {δ : ℝ} {ξ : RectangleW d hh}

/-- A reading determines its rectangle. -/
theorem IsRectangleReading.unique [CompactSpace S]
    {q q' : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ)
    (hr' : IsRectangleReading a b c e J q' hh Φ Ψ δ ξ) : q = q' := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace S d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) _
  let _ := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace S d)
  obtain ⟨_, _, _, _, _, _, ρ, _, -, hc, hq, -, ⟨⟨r, hr₀, hle⟩, hs⟩, -⟩ := hr
  obtain ⟨_, _, _, _, _, _, ρ', _, -, -, hq', -, ⟨⟨r', hr₀', hle'⟩, hs'⟩, -⟩ := hr'
  refine Prod.ext (hq.trans hq'.symm) (eq_of_isBandSection_rectangle (ρ := max ρ ρ') (δ := δ) (ξ := Punctured.rep ξ) (Φ := Φ)
    hc.height_pos
    ?_ ?_)
  · exact ⟨⟨r', hr₀'.trans_le (le_max_right _ _), hle'⟩, hs'⟩
  · exact ⟨⟨r, hr₀.trans_le (le_max_left _ _), hle⟩, hs⟩

variable (hS : IsRectangleSpace a b c e J x y z v M) {u : M}
  (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ) {α : ℝ}
include hS hr

/-- Framing by the height column and an equation persists near a reading. -/
theorem IsRectangleSpace.eventually_isFraming {g : RectangleW d hh →L[ℝ] ℝ}
    (hfr : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α g)
      (sliceLinearization J hh Φ δ ξ)) :
    ∀ᶠ ζ : ℝ × RectangleW d hh in 𝓝 (δ, ξ),
      IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ ζ.1 ζ.2) α g)
        (sliceLinearization J hh Φ ζ.1 ζ.2) := by
  set q : ℝ × RectangleW d hh →L[ℝ] ℝ := α • ContinuousLinearMap.fst ℝ ℝ (RectangleW d hh) +
    g.comp (ContinuousLinearMap.snd ℝ ℝ (RectangleW d hh))
  have hcont : ContinuousAt
      (fun ζ : ℝ × RectangleW d hh => (heightLinearization J hh Φ ζ.1 ζ.2).prod q) (δ, ξ) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
      (f := fun ζ : ℝ × RectangleW d hh => (heightLinearization J hh Φ ζ.1 ζ.2, q))
      ((hS.continuousAt_linearization hr).prodMk continuousAt_const)
  have hb : Function.Bijective ((heightLinearization J hh Φ δ ξ).prod q) :=
    (isFraming_coordinateBorder_iff _).1 hfr
  let e := ContinuousLinearEquiv.ofBijective ((heightLinearization J hh Φ δ ξ).prod q)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  filter_upwards [hcont.eventually_mem
    (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩)]
    with ζ ⟨e', he'⟩
  refine (isFraming_coordinateBorder_iff _).2 ?_
  show Function.Bijective ⇑((heightLinearization J hh Φ ζ.1 ζ.2).prod q)
  rw [← he']
  exact e'.bijective

/-- **The readings as a function of a coordinate.** -/
theorem IsRectangleSpace.exists_inverse {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ rectangleStrip h)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hfr : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
      (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ)) :
    ∃ (γ : ℝ → ℝ × RectangleW d hh) (t : ℝ) (η : RectangleW d hh),
      HasStrictDerivAt γ (t, η) (rectangleCoordinate h Ψ α p₀ ℓ u.1) ∧
      (∃ U ∈ 𝓝 (rectangleCoordinate h Ψ α p₀ ℓ u.1), ContinuousOn γ U) ∧
      γ (rectangleCoordinate h Ψ α p₀ ℓ u.1) = (δ, ξ) ∧
      heightLinearization J hh Φ δ ξ (t, η) = 0 ∧ α * t + ℓ (Punctured.rep η p₀) = 1 ∧
      ∀ O ∈ 𝓝 (δ, ξ), ∀ᶠ w : M in 𝓝 u,
        γ (rectangleCoordinate h Ψ α p₀ ℓ w.1) ∈ O ∧
          IsRectangleReading a b c e J w.1 hh Φ Ψ (γ (rectangleCoordinate h Ψ α p₀ ℓ w.1)).1
            (γ (rectangleCoordinate h Ψ α p₀ ℓ w.1)).2 := by
  set q : ℝ × RectangleW d hh →L[ℝ] ℝ := α • ContinuousLinearMap.fst ℝ ℝ (RectangleW d hh) +
    (ℓ.comp (rectangleEval hh p₀)).comp (ContinuousLinearMap.snd ℝ ℝ (RectangleW d hh)) with hq
  have hqe : ∀ ζ, q ζ = α * ζ.1 + ℓ (Punctured.rep ζ.2 p₀) := fun ζ => by simp [hq]
  set F : ℝ × RectangleW d hh → RectangleE d h := fun ζ =>
    rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, ζ.1), ζ.2)
  set G : ℝ × RectangleW d hh → RectangleE d h × ℝ := fun ζ => (F ζ, α * h + q ζ) with hG
  have hd := (hS.hasStrictFDerivAt hr).prodMk (q.hasStrictFDerivAt.const_add (α * h))
  have hb : Function.Bijective ((heightLinearization J hh Φ δ ξ).prod q) :=
    (isFraming_coordinateBorder_iff _).1 hfr
  let e' := ContinuousLinearEquiv.ofBijective ((heightLinearization J hh Φ δ ξ).prod q)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  have hs : HasStrictFDerivAt G (e' : _ →L[ℝ] _) (δ, ξ) := by
    simpa [e', hG, ContinuousLinearEquiv.coe_ofBijective] using hd
  have hval : ∀ (w : M) (ζ : ℝ × RectangleW d hh),
      IsRectangleReading a b c e J w.1 hh Φ Ψ ζ.1 ζ.2 →
        G ζ = (0, rectangleCoordinate h Ψ α p₀ ℓ w.1) := fun w ζ hζ => by
    refine Prod.ext ?_ ((show α * h + q ζ = _ from ?_).trans (hζ.coordinate_eq α hp₀ ℓ).symm)
    · obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, h0⟩ := hζ
      exact h0
    · rw [hqe]; ring
  set c₀ := rectangleCoordinate h Ψ α p₀ ℓ u.1
  have hu : G (δ, ξ) = (0, c₀) := hval u (δ, ξ) hr
  refine ⟨fun s => hs.localInverse G e' (δ, ξ) (0, s), (e'.symm (0, 1)).1, (e'.symm (0, 1)).2,
    ?_, ⟨(fun s => ((0 : RectangleE d h), s)) ⁻¹' (hs.toOpenPartialHomeomorph G).target, ?_, ?_⟩,
    ?_, ?_, ?_, fun O hO => ?_⟩
  · have h1 := hs.to_localInverse
    rw [hu] at h1
    exact h1.comp_hasStrictDerivAt _
      ((hasStrictDerivAt_const _ 0).prodMk (hasStrictDerivAt_id _))
  · exact (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      ((hs.toOpenPartialHomeomorph G).open_target.mem_nhds
        (hu ▸ hs.image_mem_toOpenPartialHomeomorph_target))
  · exact (hs.toOpenPartialHomeomorph G).continuousOn_symm.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs' => hs'
  · show hs.localInverse G e' (δ, ξ) (0, c₀) = (δ, ξ)
    rw [← hu]
    exact hs.localInverse_apply_image
  · exact (congrArg Prod.fst (e'.apply_symm_apply (0, (1 : ℝ))) :)
  · exact (hqe _).symm.trans (congrArg Prod.snd (e'.apply_symm_apply (0, (1 : ℝ))) :)
  filter_upwards [hS.eventually_exists_reading hr (isFredholm_of_isFraming_coordinateBorder hfr)
    (inter_mem hO hs.eventually_left_inverse)] with w ⟨ζ, hζ, hread⟩
  have hinv : hs.localInverse G e' (δ, ξ) (0, rectangleCoordinate h Ψ α p₀ ℓ w.1) = ζ :=
    hval w ζ hread ▸ hζ.2
  exact ⟨hinv.symm ▸ hζ.1, hinv.symm ▸ hread⟩

/-- **A coordinate is injective near a rectangle at which it frames.** -/
theorem IsRectangleSpace.exists_nhds_injOn [CompactSpace S] {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ rectangleStrip h) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hfr : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
      (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ)) :
    ∃ N ∈ 𝓝 u, InjOn (fun w : M => rectangleCoordinate h Ψ α p₀ ℓ w.1) N := by
  obtain ⟨γ, -, -, -, -, -, -, -, hread⟩ := hS.exists_inverse hr hp₀ hfr
  refine ⟨_, hread univ univ_mem, fun w hw w' hw' heq => ?_⟩
  have h1 := hw.2
  rw [show rectangleCoordinate h Ψ α p₀ ℓ w.1 = rectangleCoordinate h Ψ α p₀ ℓ w'.1 from heq]
    at h1
  exact Subtype.ext (h1.unique hw'.2)

omit hr in
/-- The sign of a border by the height column and an equation is constant along a path of
readings. -/
theorem IsRectangleSpace.sign_eq_of_path {o : RectangleSignFunction S d}
    (ho : IsRectangleOrientation a b c e J M o) {ζ : ℝ → ℝ × RectangleW d hh} {q : ℝ → M}
    {g : RectangleW d hh →L[ℝ] ℝ}
    (hread : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectangleReading a b c e J (q τ).1 hh Φ Ψ (ζ τ).1 (ζ τ).2)
    (hc : ContinuousOn ζ (Icc 0 1))
    (hfr : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectangleFraming
      (coordinateBorder (heightLinearization J hh Φ (ζ τ).1 (ζ τ).2) α g)
      (sliceLinearization J hh Φ (ζ τ).1 (ζ τ).2)) :
    o h hh Φ (ζ 1).1 (ζ 1).2 (coordinateBorder (heightLinearization J hh Φ (ζ 1).1 (ζ 1).2) α g) =
      o h hh Φ (ζ 0).1 (ζ 0).2
        (coordinateBorder (heightLinearization J hh Φ (ζ 0).1 (ζ 0).2) α g) := by
  have hD : ContinuousOn (fun τ => heightLinearization J hh Φ (ζ τ).1 (ζ τ).2) (Icc 0 1) :=
    fun τ hτ => (hS.continuousAt_linearization (hread τ hτ)).comp_continuousWithinAt (f := ζ) (hc τ hτ)
  have hL : ContinuousOn (fun τ => sliceLinearization J hh Φ (ζ τ).1 (ζ τ).2) (Icc 0 1) :=
    hD.clm_comp continuousOn_const
  have key := Orientation.Realisation.transportSign_of_varying
    (banachRealisation (RectangleW d hh) (RectangleE d h))
    (Dt := fun τ => ⇑(sliceLinearization J hh Φ (ζ τ).1 (ζ τ).2))
    (Lt := fun τ => sliceLinearization J hh Φ (ζ τ).1 (ζ τ).2)
    (ψ := fun τ (_ : Fin 1) => heightLinearization J hh Φ (ζ τ).1 (ζ τ).2 (1, 0))
    (Q := fun _ w (_ : Fin 1) => g w) (M := fun _ (_ _ : Fin 1) => α)
    (eψ := fun τ (_ : Fin 1) => heightLinearization J hh Φ (ζ τ).1 (ζ τ).2 (1, 0))
    (ℓ := fun _ (_ : Fin 1) => g)
    (fun τ _ => banachRealisation_realises _)
    (fun τ hτ => isFredholm_of_isFraming_coordinateBorder (hfr τ hτ)) hL hfr
    (fun τ _ j h => rfl) (continuousOn_pi.2 fun _ => hD.clm_apply continuousOn_const)
    (fun τ _ i w => rfl) continuousOn_const continuousOn_const
  rw [ho.transport h hh Φ Ψ (fun τ => (ζ τ).1) (fun τ => (ζ τ).2) (fun τ => (q τ).1) _ _ 1
    (fun τ hτ => ⟨(q τ).2, hread τ hτ⟩) hc.fst hc.snd hL (hfr 0 (left_mem_Icc.2 zero_le_one))
    (hfr 1 (right_mem_Icc.2 zero_le_one)) key, one_mul]

/-- **The sign of a coordinate is constant near a rectangle** of a space that is a curve there. -/
theorem IsRectangleSpace.eventually_sign_eq {o : RectangleSignFunction S d}
    (ho : IsRectangleOrientation a b c e J M o) (φ : OpenPartialHomeomorph M ℝ) (hu : u ∈ φ.source)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ rectangleStrip h) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hfr : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
      (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ)) :
    ∀ᶠ w : M in 𝓝 u, ∃ (δ' : ℝ) (ξ' : RectangleW d hh),
      IsRectangleReading a b c e J w.1 hh Φ Ψ δ' ξ' ∧
      IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ' ξ') α
        (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ' ξ') ∧
      o h hh Φ δ' ξ' (coordinateBorder (heightLinearization J hh Φ δ' ξ') α
          (ℓ.comp (rectangleEval hh p₀))) =
        o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
          (ℓ.comp (rectangleEval hh p₀))) := by
  obtain ⟨γ, -, -, -, ⟨U, hU, hγ⟩, hγ₀, -, -, hread⟩ := hS.exists_inverse hr hp₀ hfr
  set C := fun w : M => rectangleCoordinate h Ψ α p₀ ℓ w.1
  have hN : ∀ᶠ w : M in 𝓝 u, (IsRectangleFraming
      (coordinateBorder (heightLinearization J hh Φ (γ (C w)).1 (γ (C w)).2) α
        (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ (γ (C w)).1 (γ (C w)).2) ∧
      IsRectangleReading a b c e J w.1 hh Φ Ψ (γ (C w)).1 (γ (C w)).2) ∧
      C w ∈ interior U :=
    (hread _ (hS.eventually_isFraming hr hfr)).and
      ((IsRectangleSpace.continuousAt_coordinate hr α hp₀ ℓ).eventually_mem
        (interior_mem_nhds.2 hU))
  obtain ⟨r, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hu))
    ((φ.continuousAt_symm (φ.map_source hu)).eventually_mem
      (show _ ∈ 𝓝 (φ.symm (φ u)) from (φ.left_inv hu).symm ▸ hN)))
  filter_upwards [φ.open_source.mem_nhds hu,
    (φ.continuousAt hu).eventually_mem (Metric.ball_mem_nhds _ hr₀)] with w hw hwr
  set q : ℝ → M := fun τ => φ.symm ((1 - τ) • φ u + τ • φ w)
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • φ u + τ • φ w ∈ Metric.ball (φ u) r := fun τ hτ =>
    convex_ball (φ u) r (Metric.mem_ball_self hr₀) hwr (sub_nonneg.2 hτ.2) hτ.1
      (sub_add_cancel 1 τ)
  have hq : ∀ τ ∈ Icc (0 : ℝ) 1, (IsRectangleFraming
      (coordinateBorder (heightLinearization J hh Φ (γ (C (q τ))).1 (γ (C (q τ))).2) α
        (ℓ.comp (rectangleEval hh p₀)))
      (sliceLinearization J hh Φ (γ (C (q τ))).1 (γ (C (q τ))).2) ∧
      IsRectangleReading a b c e J (q τ).1 hh Φ Ψ (γ (C (q τ))).1 (γ (C (q τ))).2) ∧
      C (q τ) ∈ interior U := fun τ hτ => (hball (hseg τ hτ)).2
  have hqc : ∀ τ ∈ Icc (0 : ℝ) 1, ContinuousAt q τ := fun τ hτ =>
    ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm (hball (hseg τ hτ)).1)
      (Continuous.continuousAt (by fun_prop))
  have hc : ContinuousOn (fun τ => γ (C (q τ))) (Icc 0 1) := fun τ hτ =>
    (ContinuousAt.comp (g := γ) (f := C ∘ q)
      (hγ.continuousAt (mem_interior_iff_mem_nhds.1 (hq τ hτ).2))
      (ContinuousAt.comp (g := C) (f := q)
        (IsRectangleSpace.continuousAt_coordinate (hq τ hτ).1.2 α hp₀ ℓ)
        (hqc τ hτ))).continuousWithinAt
  have key := hS.sign_eq_of_path ho (fun τ hτ => (hq τ hτ).1.2) hc fun τ hτ => (hq τ hτ).1.1
  have e0 : q 0 = u := by simp [q, φ.left_inv hu]
  have e1 : q 1 = w := by simp [q, φ.left_inv hw]
  simp only [e0, e1, show γ (C u) = (δ, ξ) from hγ₀] at key
  have h1 := (hq 1 (right_mem_Icc.2 zero_le_one)).1
  rw [e1] at h1
  exact ⟨_, _, h1.2, h1.1, key⟩

end FloerTheory.RectangleSigns

end
